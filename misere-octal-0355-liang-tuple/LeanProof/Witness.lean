import LeanProof.KernelCertificate

namespace Octal355

def original : Position := [22,3,2,2,2,2,2,2,2,2]
def reduced : Position := [21,2,2,2,2,2,2,2,2,2]

/-- The two-heap clause of Definition 3.4 for (20,2,1,1). -/
def prediction : Prop :=
  ∀ a b : Nat, ∀ rest : Position,
    canonical (a :: b :: rest) = a :: b :: rest →
    20 + 2 ≤ a → 1 + 1 ≤ b →
    outcome (a :: b :: rest) = outcome (canonical ((a-1) :: (b-1) :: rest))

theorem printed_tuple_fails : ¬ prediction := by
  intro h
  have he := h 22 3 [2,2,2,2,2,2,2,2] (by rw [canonical_eq]; rfl) (by decide) (by decide)
  have hr : canonical [22-1,3-1,2,2,2,2,2,2,2,2] = reduced := by
    rw [canonical_eq]
    rfl
  rw [hr, original_outcome] at he
  exact Bool.noConfusion (he.trans reduced_outcome)

#print axioms Octal355.original_outcome
#print axioms Octal355.reduced_outcome
#print axioms Octal355.printed_tuple_fails

end Octal355
