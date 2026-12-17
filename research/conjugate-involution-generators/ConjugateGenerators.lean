import Target
import Mathlib.GroupTheory.Subgroup.Simple

namespace InvolutionGenerators

variable {G : Type*} [Group G]

private theorem finite_support {S : Set G} {x : G} (hx : x ∈ Subgroup.closure S) :
    ∃ T : Set G, T.Finite ∧ T ⊆ S ∧ x ∈ Subgroup.closure T := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨{x}, Set.finite_singleton x, Set.singleton_subset_iff.mpr hx,
      Subgroup.subset_closure (Set.mem_singleton x)⟩
  | one =>
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subgroup.one_mem _⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨V, hV, subV, hx⟩ := ihx
    obtain ⟨W, hW, subW, hy⟩ := ihy
    exact ⟨V ∪ W, hV.union hW, Set.union_subset subV subW,
      Subgroup.mul_mem _ (Subgroup.closure_mono Set.subset_union_left hx)
        (Subgroup.closure_mono Set.subset_union_right hy)⟩
  | inv x _ ih =>
    obtain ⟨V, hV, subV, hx⟩ := ih
    exact ⟨V, hV, subV, Subgroup.inv_mem _ hx⟩

/-- Each nonidentity conjugacy class of a finitely generated simple group
contains a finite generating set. -/
theorem finite_conjugate_generators [IsSimpleGroup G]
    (fg : ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤)
    {a : G} (ha : a ≠ 1) :
    ∃ T : Set G, T.Finite ∧ (∀ x ∈ T, IsConj a x) ∧ Subgroup.closure T = ⊤ := by
  classical
  let A := ({a} : Set G)
  have top : Subgroup.normalClosure A = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.normalClosure A) with h | h
    · have member : a ∈ Subgroup.normalClosure A :=
        Subgroup.subset_normalClosure (Set.mem_singleton a)
      exact (ha (by simpa [h] using member)).elim
    · exact h
  obtain ⟨S, finiteS, generates⟩ := fg
  have member (x : G) : x ∈ Subgroup.closure (Group.conjugatesOfSet A) := by
    change x ∈ Subgroup.normalClosure A
    rw [top]
    exact Subgroup.mem_top _
  choose V finiteV subV memV using fun x : S => finite_support (member x)
  let T : Set G := ⋃ x : S, V x
  have : Finite S := finiteS
  refine ⟨T, Set.finite_iUnion finiteV, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hz, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp (subV y hy)
    have zeq : z = a := hz
    simpa [zeq] using hconj
  · apply top_unique
    rw [← generates, Subgroup.closure_le]
    intro x hx
    exact Subgroup.closure_mono (Set.subset_iUnion V ⟨x, hx⟩) (memV ⟨x, hx⟩)

theorem exists_involution [Nontrivial G] (hp : IsPGroup 2 G) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨k, hk⟩ := hp.exists_orderOf_eq_pow a
  cases k with
  | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hk))).elim
  | succ k =>
    have divisor : 2 ^ k ∣ orderOf a := by
      rw [hk, pow_succ]
      exact dvd_mul_right _ _
    have nonzero : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
    have horder : orderOf (a ^ (2 ^ k : ℕ)) = 2 := by
      rw [orderOf_pow_of_dvd nonzero divisor, hk, pow_succ,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero nonzero)]
    refine ⟨a ^ (2 ^ k : ℕ), ?_, ?_⟩
    · intro eq
      rw [eq, orderOf_one] at horder
      contradiction
    · simpa only [horder] using pow_orderOf_eq_one (a ^ (2 ^ k : ℕ))

theorem finite_involution_generators [IsSimpleGroup G]
    (fg : ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤) (hp : IsPGroup 2 G) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 ∧
      ∃ T : Set G, T.Finite ∧ (∀ x ∈ T, IsConj a x) ∧ Subgroup.closure T = ⊤ := by
  obtain ⟨a, ha, ha2⟩ := exists_involution hp
  exact ⟨a, ha, ha2, finite_conjugate_generators fg ha⟩

end InvolutionGenerators

#print axioms InvolutionGenerators.finite_involution_generators
