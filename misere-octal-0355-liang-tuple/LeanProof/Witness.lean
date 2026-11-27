import LeanProof.Octal355

namespace Octal355

def original : Position := [22,3,2,2,2,2,2,2,2,2]
def reduced : Position := [21,2,2,2,2,2,2,2,2,2]

def parseRow (s : String) : Option (Position × Outcome) := do
  let tag :: ns := (s.splitOn ",") | none
  let b ← if tag == "N" then some N else if tag == "P" then some P else none
  let u ← ns.mapM String.toNat?
  return (u,b)

def cert : Certificate :=
  ((include_str "certificate.csv").splitOn "\n").foldl (fun m s =>
    match parseRow s with
    | some (u,b) => m.insert u b
    | none => m) {}

set_option maxRecDepth 4096 in
private theorem checked : check cert = true := by native_decide

theorem original_outcome : outcome [22,3,2,2,2,2,2,2,2,2] = P :=
  sound cert checked original P (by native_decide)

theorem reduced_outcome : outcome [21,2,2,2,2,2,2,2,2,2] = N :=
  sound cert checked reduced N (by native_decide)

/-- Definition 3.4 instantiated with (20,2,1,1). -/
def prediction : Prop :=
  ∀ a b : Nat, ∀ rest : Position,
    canonical (a :: b :: rest) = a :: b :: rest →
    20 + 2 ≤ a → 1 + 1 ≤ b →
    outcome (a :: b :: rest) = outcome (canonical ((a-1) :: (b-1) :: rest))

theorem printed_tuple_fails : ¬ prediction := by
  intro h
  have he := h 22 3 [2,2,2,2,2,2,2,2] (by native_decide) (by decide) (by decide)
  have hr : canonical [22-1,3-1,2,2,2,2,2,2,2,2] = reduced := by native_decide
  rw [hr, original_outcome] at he
  exact Bool.noConfusion (he.trans reduced_outcome)

#print axioms Octal355.original_outcome
#print axioms Octal355.reduced_outcome
#print axioms Octal355.printed_tuple_fails

end Octal355
