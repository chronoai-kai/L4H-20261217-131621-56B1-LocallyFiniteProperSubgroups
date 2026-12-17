import Mathlib.GroupTheory.PGroup

def locallyFiniteSubgroups (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ →
    ∀ S : Set H, S.Finite → Finite (Subgroup.closure S)

def wishpool_target_prop : Prop :=
  ∃ (G : Type) (_ : Group G), Infinite G ∧
    (∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤) ∧
    IsPGroup 2 G ∧
    (∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n = 1) ∧
    locallyFiniteSubgroups G