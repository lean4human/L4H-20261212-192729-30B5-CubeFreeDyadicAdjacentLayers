import Mathlib

def ProjectiveCubeFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ¬ ∃ x y z : G, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧ x + z ∈ A ∧
    y + z ∈ A ∧ x + y + z ∈ A

def CubeLayer {m : ℕ} (k : ℕ) (x : ZMod m) : Prop :=
  let r := padicValNat 2 m
  if k < r then 2 ^ k ∣ x.val ∧ ¬ 2 ^ (k + 1) ∣ x.val else 2 ^ r ∣ x.val

noncomputable def CubeLayerDensity {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (k : ℕ) : ℝ := by
  classical
  exact ((A.filter (CubeLayer k)).card : ℝ) /
    (Finset.univ.filter (CubeLayer (m := m) k)).card

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) [NeZero m], Even m → ¬ 3 ∣ m →
    ∀ A : Finset (ZMod m), ProjectiveCubeFree A → 2/3 ≤ CubeLayerDensity A 0 →
      ∀ k : ℕ, 1 ≤ k → k ≤ padicValNat 2 m →
        CubeLayerDensity A k + CubeLayerDensity A (k + 1) ≤ 1
