import Std

namespace Octal716

abbrev Position := List Nat
abbrev Outcome := Bool
abbrev P : Outcome := false
abbrev N : Outcome := true

def canonical (u : Position) : Position :=
  (u.filter (· > 0)).mergeSort (· ≥ ·)

/-- `false` decodes 0.716; `true` decodes 0.717. Bit 1 at
    removal 3 is the only difference. -/
def heapMoves (seven : Bool) (n : Nat) : List Position :=
  (if n == 1 || n == 2 || (seven && n == 3) then [[]] else []) ++
  (if n > 1 then [[n-1]] else []) ++
  (if n > 3 then [[n-3]] else []) ++
  ([1, 3].flatMap fun s =>
    let r := n-s
    (List.range (r/2)).map fun j => [r-(j+1), j+1])

def rawMoves (seven : Bool) : Position → List Position
  | [] => []
  | n :: ns => (heapMoves seven n).map (· ++ ns) ++ (rawMoves seven ns).map (n :: ·)

def moves (seven : Bool) (u : Position) : List Position :=
  ((rawMoves seven u).map canonical).filter fun v => v.sum < u.sum

/-- Terminal positions are N; otherwise N iff some move has outcome P. -/
def outcome (seven : Bool) (u : Position) : Outcome :=
  let cs := (moves seven u).attach
  (moves seven u).isEmpty || cs.any (fun v => !(outcome seven v.val))
termination_by u.sum
decreasing_by
  exact (List.mem_filter.mp v.property).2 |> of_decide_eq_true

-- The library merge sort does not reduce on literals in the kernel. Use a
-- structurally recursive sorter and prove it computes the very same lists.
def insertDesc (a : Nat) : Position → Position
  | [] => [a]
  | b :: bs => if a ≥ b then a :: b :: bs else b :: insertDesc a bs

def sortDesc : Position → Position
  | [] => []
  | a :: as => insertDesc a (sortDesc as)

private theorem insert_perm (a : Nat) (xs : Position) :
    (insertDesc a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [insertDesc]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b bs)

private theorem insert_sorted (a : Nat) (xs : Position)
    (h : xs.Pairwise (· ≥ ·)) : (insertDesc a xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := List.pairwise_cons.mp h
    simp only [insertDesc]
    split
    · rename_i hab
      exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact Nat.le_trans (hb x hx) hab, h⟩
    · rename_i hab
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hs⟩
      rcases List.mem_cons.mp ((insert_perm a bs).mem_iff.mp hx) with rfl | hx
      · omega
      · exact hb x hx

private theorem sort_perm (xs : Position) : (sortDesc xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih => exact (insert_perm a _).trans (ih.cons a)

private theorem sort_sorted (xs : Position) : (sortDesc xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact insert_sorted a _ ih

private theorem sorted_unique (xs ys : Position) (p : xs.Perm ys)
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact p.nil_eq
  | cons a as ih =>
    cases ys with
    | nil => have := p.length_eq; simp at this
    | cons b bs =>
      have hmax {z x : Nat} {zs : Position} (h : (z :: zs).Pairwise (· ≥ ·))
          (hm : x ∈ z :: zs) : x ≤ z := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp h).1 x hm
      have hab : a = b := Nat.le_antisymm (hmax hy (p.mem_iff.mp (by simp)))
        (hmax hx (p.mem_iff.mpr (by simp)))
      subst b
      exact congrArg (a :: ·) (ih bs ((List.perm_cons a).mp p) hx.tail hy.tail)

def canonicalK (u : Position) : Position := sortDesc (u.filter (· > 0))

theorem canonical_eq (u : Position) : canonical u = canonicalK u := by
  unfold canonical canonicalK
  apply sorted_unique _ _ ((List.mergeSort_perm _ _).trans (sort_perm _).symm)
  · have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≥ b))
        (by intro a b c h₁ h₂; simp_all; omega)
        (by intro a b; simp; omega) (u.filter (· > 0))
    simpa using h
  · exact sort_sorted _

def movesK (seven : Bool) (u : Position) : List Position :=
  ((rawMoves seven u).map canonicalK).filter fun v => v.sum < u.sum

theorem moves_eq (seven : Bool) (u : Position) : moves seven u = movesK seven u := by
  have hf : canonical = canonicalK := funext canonical_eq
  simp only [moves, movesK, hf]

/-- A certificate for a losing state checks every child (including duplicate moves). -/
inductive AllN (seven : Bool) : List Position → Prop where
  | nil : AllN seven []
  | cons : outcome seven u = N → AllN seven us → AllN seven (u :: us)

private theorem allN_no_p (h : AllN seven cs) : cs.any (fun v => !(outcome seven v)) = false := by
  induction h with
  | nil => rfl
  | cons h hd ih => simp [h, ih]

theorem certifyP (seven : Bool) (u : Position) (v : Position) (vs : List Position)
    (hm : movesK seven u = v :: vs) (hc : AllN seven (v :: vs)) : outcome seven u = P := by
  rw [outcome, List.any_subtype (g := fun v => !(outcome seven v)) (fun _ _ => rfl),
    List.unattach_attach, moves_eq, hm, allN_no_p hc]
  rfl

theorem certifyTerminal (seven : Bool) (u : Position) (hm : movesK seven u = []) : outcome seven u = N := by
  rw [outcome, moves_eq, hm]
  rfl

theorem certifyN (seven : Bool) (u v : Position) (hm : (movesK seven u).contains v = true)
    (hp : outcome seven v = P) : outcome seven u = N := by
  rw [outcome, List.any_subtype (g := fun v => !(outcome seven v)) (fun _ _ => rfl),
    List.unattach_attach, moves_eq]
  have hv : v ∈ movesK seven u := List.contains_iff_mem.mp hm
  have h : (movesK seven u).any (fun v => !(outcome seven v)) = true :=
    List.any_eq_true.mpr ⟨v, hv, by simp [hp]⟩
  simp [h]

end Octal716
