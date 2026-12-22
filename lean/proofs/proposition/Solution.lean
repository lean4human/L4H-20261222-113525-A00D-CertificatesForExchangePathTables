import Target
import Mathlib

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · decide
  · intro row hrow
    simp only [exchangeTable, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals unfold certificateHolds
    all_goals dsimp only
    all_goals decide
