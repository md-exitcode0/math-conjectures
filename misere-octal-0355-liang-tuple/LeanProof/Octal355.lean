import Std

namespace Octal355

abbrev Position := List Nat
abbrev Outcome := Bool
abbrev P : Outcome := false
abbrev N : Outcome := true

def canonical (u : Position) : Position :=
  (u.filter (· > 0)).mergeSort (· ≥ ·)

/-- One heap: 3 = delete or keep; 5 = delete or split. A split
    enumerates each unordered pair of strictly positive remainders. -/
def heapMoves (n : Nat) : List Position :=
  (if n == 1 || n == 2 || n == 3 then [[]] else []) ++
  (if n > 1 then [[n - 1]] else []) ++
  ([2, 3].flatMap fun s =>
    let r := n - s
    (List.range (r / 2)).map fun j => [r - (j+1), j+1])

/-- Select one heap by index, leaving the other heaps unchanged. -/
def rawMoves : Position → List Position
  | [] => []
  | n :: ns => (heapMoves n).map (· ++ ns) ++ (rawMoves ns).map (n :: ·)

def moves (u : Position) : List Position :=
  ((rawMoves u).map canonical).filter fun v => v.sum < u.sum

/-- Terminal positions are N; otherwise N iff a child is P. -/
def outcome (u : Position) : Outcome :=
  let cs := (moves u).attach
  (moves u).isEmpty || cs.any (fun v => !(outcome v.val))
termination_by u.sum
decreasing_by
  exact (List.mem_filter.mp v.property).2 |> of_decide_eq_true

abbrev Certificate := Std.HashMap Position Outcome

def localCheck (m : Certificate) (u : Position) (b : Outcome) : Bool :=
  let cs := moves u
  cs.all (fun v => (m[v]?).isSome) &&
  (b == (cs.isEmpty || cs.any (fun v => m[v]? == some P)))

def check (m : Certificate) : Bool :=
  m.toList.all fun (u, b) => localCheck m u b

/-- A closed, locally consistent certificate proves actual outcomes. -/
theorem sound (m : Certificate) (h : check m = true) (u : Position)
    (b : Outcome) (hu : m[u]? = some b) : outcome u = b := by
  have hm : (u, b) ∈ m.toList := by
    simpa only [Std.HashMap.mem_toList_iff_getElem?_eq_some] using hu
  have hl := List.all_eq_true.mp h (u, b) hm
  change localCheck m u b = true at hl
  unfold localCheck at hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨hc, hb⟩ := hl
  have heq : ∀ v ∈ moves u, m[v]? = some (outcome v) := by
    intro v hv
    have hs := List.all_eq_true.mp hc v hv
    cases hm' : m[v]? with
    | none => simp [hm'] at hs
    | some x =>
      rw [sound m h v x hm']
  have ha : (moves u).attach.any (fun v => !(outcome v.val)) =
      (moves u).any (fun v => m[v]? == some P) := by
    rw [List.any_subtype (g := fun v => !(outcome v)) (fun _ _ => rfl)]
    simp only [List.unattach_attach]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨v, hv, ht⟩ <;> refine ⟨v, hv, ?_⟩
    · rw [heq v hv]
      simpa [P] using ht
    · rw [heq v hv] at ht
      simpa [P] using ht
  rw [outcome, ha]
  simpa using (beq_iff_eq.mp hb).symm
termination_by u.sum
decreasing_by
  exact (List.mem_filter.mp hv).2 |> of_decide_eq_true

end Octal355
