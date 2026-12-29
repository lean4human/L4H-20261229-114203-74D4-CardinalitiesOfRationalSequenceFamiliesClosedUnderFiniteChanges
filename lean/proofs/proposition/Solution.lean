import Mathlib
import Target

def Hong.near (x : ℕ → ℚ) : Set (ℕ → ℚ) := {y | ∃ n : ℕ, ∀ i ≥ n, x i = y i}

theorem Hong.self_mem_near (x : ℕ → ℚ) : x ∈ Hong.near x := ⟨0, fun _ _ => rfl⟩

theorem Hong.near_countable (x : ℕ → ℚ) : (Hong.near x).Countable := by
  have hcover : Hong.near x = ⋃ n : ℕ, {y : ℕ → ℚ | ∀ i ≥ n, x i = y i} := by
    ext y
    simp [Hong.near]
  rw [hcover]
  refine Set.countable_iUnion (fun n => ?_)
  have h : Countable ({y : ℕ → ℚ | ∀ i ≥ n, x i = y i} : Set (ℕ → ℚ)) := by
    have hinj : Function.Injective
        (fun y : ({y : ℕ → ℚ | ∀ i ≥ n, x i = y i} : Set (ℕ → ℚ)) =>
          fun i : Fin n => (y : ℕ → ℚ) i.val) := by
      intro a b hab
      apply Subtype.ext
      funext i
      by_cases hi : i < n
      · exact congrFun hab ⟨i, hi⟩
      · rw [← a.property i (by omega), ← b.property i (by omega)]
    exact hinj.countable
  exact Set.countable_coe_iff.mp h

theorem Hong.mk_seq : Cardinal.mk (ℕ → ℚ) = Cardinal.continuum := by
  have hq : Cardinal.mk ℚ = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 ℚ
  have hpow : Cardinal.mk ℚ ^ Cardinal.mk ℕ = Cardinal.mk (ℕ → ℚ) := Cardinal.power_def ℚ ℕ
  rw [← hpow, hq, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

theorem Hong.aleph0_le_of_closed (S : Set (ℕ → ℚ)) (hne : S.Nonempty)
    (hcl : ∀ x ∈ S, ∀ y : ℕ → ℚ, (∃ n : ℕ, ∀ i ≥ n, x i = y i) → y ∈ S) :
    Cardinal.aleph0 ≤ Cardinal.mk S := by
  obtain ⟨x, hx⟩ := hne
  have hmem : ∀ k : ℕ, (fun i => if i = k then x i + 1 else x i) ∈ S := by
    intro k
    refine hcl x hx _ ⟨k + 1, fun i hi => ?_⟩
    have hik : i ≠ k := by omega
    simp [hik]
  have hinj : Function.Injective
      (fun k : ℕ => (⟨fun i => if i = k then x i + 1 else x i, hmem k⟩ : S)) := by
    intro k l hkl
    by_contra hne
    have hval : (if k = k then x k + 1 else x k) = (if k = l then x k + 1 else x k) :=
      congrFun (congrArg Subtype.val hkl) k
    have hk : (if k = k then x k + 1 else x k) = x k + 1 := by simp
    have hl : (if k = l then x k + 1 else x k) = x k := by simp [hne]
    rw [hk, hl] at hval
    linarith
  calc Cardinal.aleph0 = Cardinal.mk ℕ := Cardinal.mk_nat.symm
    _ ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hinj

theorem wishpool_solution : wishpool_target_prop := by
  intro κ
  constructor
  · rintro ⟨S, hne, hcl, hcard⟩
    refine ⟨hcard ▸ Hong.aleph0_le_of_closed S hne hcl, ?_⟩
    calc κ = Cardinal.mk S := hcard.symm
      _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_set_le S
      _ = Cardinal.continuum := Hong.mk_seq
  · rintro ⟨h1, h2⟩
    have hle : κ ≤ Cardinal.mk (ℕ → ℚ) := by rw [Hong.mk_seq]; exact h2
    obtain ⟨T, hT⟩ := Cardinal.le_mk_iff_exists_set.mp hle
    have hTne : T.Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hT]
      exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos h1)
    obtain ⟨x0, hx0⟩ := hTne
    have : Nonempty T := ⟨⟨x0, hx0⟩⟩
    refine ⟨⋃ x ∈ T, Hong.near x, ⟨x0, ?_⟩, ?_, ?_⟩
    · exact Set.mem_biUnion hx0 (Hong.self_mem_near x0)
    · rintro y hy z ⟨m, hm⟩
      simp only [Set.mem_iUnion, exists_prop] at hy ⊢
      obtain ⟨x, hxT, n, hn⟩ := hy
      refine ⟨x, hxT, max n m, fun i hi => ?_⟩
      have hin : i ≥ n := le_trans (le_max_left n m) hi
      have him : i ≥ m := le_trans (le_max_right n m) hi
      exact (hn i hin).trans (hm i him)
    · refine le_antisymm ?_ ?_
      · refine le_trans (Cardinal.mk_biUnion_le _ _) ?_
        have hsup : (⨆ x : T, Cardinal.mk (Hong.near (x : ℕ → ℚ))) ≤ Cardinal.aleph0 :=
          ciSup_le fun x => Cardinal.mk_le_aleph0_iff.mpr
            (Set.countable_coe_iff.mpr (Hong.near_countable _))
        calc Cardinal.mk T * (⨆ x : T, Cardinal.mk (Hong.near (x : ℕ → ℚ)))
            ≤ Cardinal.mk T * Cardinal.aleph0 := mul_le_mul' le_rfl hsup
          _ = κ := by
              rw [hT, Cardinal.mul_eq_max h1 le_rfl, max_eq_left h1]
      · rw [← hT]
        exact Cardinal.mk_le_mk_of_subset fun x hx => Set.mem_biUnion hx (Hong.self_mem_near x)
