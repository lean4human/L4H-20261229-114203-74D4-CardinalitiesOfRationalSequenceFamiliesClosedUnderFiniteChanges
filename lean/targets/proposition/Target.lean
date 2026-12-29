import Mathlib

def wishpool_target_prop : Prop := (
∀ κ : Cardinal.{0}, (∃ S : Set (ℕ → ℚ), S.Nonempty ∧ (∀ x ∈ S, ∀ y : ℕ → ℚ, (∃ n : ℕ, ∀ i ≥ n, x i = y i) → y ∈ S) ∧ Cardinal.mk S = κ) ↔ Cardinal.aleph0 ≤ κ ∧ κ ≤ Cardinal.continuum
)
