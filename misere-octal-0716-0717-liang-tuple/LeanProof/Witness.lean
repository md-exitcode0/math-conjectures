import LeanProof.Game6
import LeanProof.Game7

namespace Octal716

/-- Two-heap clause of Definition 3.4 for (22,2,2,1). -/
def prediction (seven : Bool) : Prop :=
  ∀ a b : Nat, ∀ rest : Position,
    canonical (a :: b :: rest) = a :: b :: rest →
    22 + 2 ≤ a → 2 + 1 ≤ b →
    outcome seven (a :: b :: rest) = outcome seven (canonical ((a-1) :: (b-1) :: rest))

private theorem fails (seven : Bool) (hp : outcome seven [24,3,1] = P)
    (hn : outcome seven [23,2,1] = N) : ¬ prediction seven := by
  intro h
  have he := h 24 3 [1] (by rw [canonical_eq]; rfl) (by decide) (by decide)
  have hr : canonical [24-1,3-1,1] = [23,2,1] := by rw [canonical_eq]; rfl
  change outcome seven [24,3,1] = outcome seven (canonical [24-1,3-1,1]) at he
  rw [hr, hp] at he
  exact Bool.noConfusion (he.trans hn)

theorem printed_tuple_fails_0716 : ¬ prediction false :=
  fails false Game6.original_outcome Game6.reduced_outcome

theorem printed_tuple_fails_0717 : ¬ prediction true :=
  fails true Game7.original_outcome Game7.reduced_outcome

#print axioms Octal716.printed_tuple_fails_0716
#print axioms Octal716.printed_tuple_fails_0717

end Octal716
