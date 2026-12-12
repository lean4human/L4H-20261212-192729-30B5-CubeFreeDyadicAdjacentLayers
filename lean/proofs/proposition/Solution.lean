import Target

private instance layerDecidable {m k : ℕ} (x : ZMod m) : Decidable (CubeLayer k x) := by
  unfold CubeLayer
  dsimp only
  split <;> infer_instance

private theorem layer_zero {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    CubeLayer 0 x ↔ x.val % 2 = 1 := by
  have h : 1 ≤ padicValNat 2 (2 * n) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne _)).1 (by
      simp)
  unfold CubeLayer
  rw [ite_eq_left (by omega : 0 < padicValNat 2 (2 * n))]
  simp only [pow_zero, one_dvd, zero_add, pow_one, true_and, Nat.dvd_iff_mod_eq_zero]
  omega

private theorem double_val {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    ((2 : ZMod (2 * n)) * x).val = 2 * (x.val % n) := by
  calc
    ((2 : ZMod (2 * n)) * x).val = ((↑(2 * x.val) : ZMod (2 * n))).val := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
    _ = _ := by rw [ZMod.val_natCast, Nat.mul_mod_mul_left]

private theorem double_preimages {n : ℕ} [NeZero (2 * n)] {x y : ZMod (2 * n)}
    (hy : y.val % 2 = 0) :
    (2 : ZMod (2 * n)) * x = y ↔ x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  have hyhalf : y.val / 2 < n := by omega
  have hmod : x.val % n = y.val / 2 ↔
      x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
    by_cases hx : x.val < n
    · rw [Nat.mod_eq_of_lt hx]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val),
        Nat.mod_eq_of_lt (by omega : x.val - n < n)]
      omega
  rw [← (ZMod.val_injective (2 * n)).eq_iff, double_val, ← hmod]
  omega


private theorem power_dvd {n j : ℕ} [NeZero (2 * n)] :
    2 ^ j ∣ 2 * n ↔ j ≤ padicValNat 2 (2 * n) :=
  Nat.pow_dvd_iff_le_padicValNat (by decide) (NeZero.ne (2 * n))

private theorem double_dvd {n d : ℕ} [NeZero (2 * n)] (hd : d ∣ n) (x : ZMod (2 * n)) :
    2 * d ∣ ((2 : ZMod (2 * n)) * x).val ↔ d ∣ x.val := by
  rw [double_val, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
    Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hd]
  exact Nat.dvd_iff_mod_eq_zero.symm

private theorem double_maps {n k : ℕ} [NeZero (2 * n)]
    (hk : k ≤ padicValNat 2 (2 * n)) {x : ZMod (2 * n)} (hx : CubeLayer k x) :
    CubeLayer (k + 1) ((2 : ZMod (2 * n)) * x) := by
  let r := padicValNat 2 (2 * n)
  have hr : 1 ≤ r := power_dvd.mp (by simp)
  change k ≤ r at hk
  change (if k < r then 2 ^ k ∣ x.val ∧ ¬ 2 ^ (k + 1) ∣ x.val else 2 ^ r ∣ x.val) at hx
  change if k + 1 < r then
      2 ^ (k + 1) ∣ ((2 : ZMod (2 * n)) * x).val ∧
        ¬ 2 ^ (k + 1 + 1) ∣ ((2 : ZMod (2 * n)) * x).val
    else 2 ^ r ∣ ((2 : ZMod (2 * n)) * x).val
  have hd (j : ℕ) (hj : j + 1 ≤ r) : 2 ^ j ∣ n := by
    have h : 2 ^ (j + 1) ∣ 2 * n := power_dvd.mpr hj
    rwa [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
  by_cases hnext : k + 1 < r
  · rw [ite_eq_left (by omega : k < r)] at hx
    rw [ite_eq_left hnext, pow_succ' 2 k, pow_succ' 2 (k + 1),
      double_dvd (hd k (by omega)), double_dvd (hd (k + 1) (by omega))]
    exact hx
  · rw [ite_eq_right hnext]
    by_cases hk' : k < r
    · rw [ite_eq_left hk'] at hx
      have he : r = k + 1 := by omega
      rw [he, pow_succ', double_dvd (hd k (by omega))]
      exact hx.1
    · rw [ite_eq_right hk'] at hx
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hh : j + 1 = r := hj.symm
      rw [← hh, pow_succ', double_dvd (hd j (by omega))]
      exact (Nat.pow_dvd_pow _ (by omega : j ≤ r)).trans hx

private theorem pair_filter_card {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  calc
    _ = ∑ x ∈ ({a, b} : Finset α), (if P x then (1 : ℕ) else 0) := by simp
    _ = _ := by rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton]

private theorem parity_quotient (d t : ℕ) (hd : d ≠ 0) :
    2 * d ∣ d * t ↔ t % 2 = 0 := by
  rw [mul_comm 2 d, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd),
    Nat.dvd_iff_mod_eq_zero]

private theorem root_layer_count {n k : ℕ} [NeZero (2 * n)]
    (hk : k ≤ padicValNat 2 (2 * n)) {y : ZMod (2 * n)}
    (hy : CubeLayer (k + 1) y) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
      (2 : ZMod (2 * n)) * x = y)).card =
        if k + 1 < padicValNat 2 (2 * n) then 2 else 1 := by
  classical
  let r := padicValNat 2 (2 * n)
  have hr : 1 ≤ r := power_dvd.mp (by simp)
  change k ≤ r at hk
  change (if k + 1 < r then 2 ^ (k + 1) ∣ y.val ∧ ¬ 2 ^ (k + 1 + 1) ∣ y.val
    else 2 ^ r ∣ y.val) at hy
  change _ = if k + 1 < r then 2 else 1
  have hy2 : 2 ∣ y.val := by
    split at hy
    · exact (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k + 1)).trans (by simpa using hy.1)
    · exact (Nat.pow_dvd_pow 2 hr).trans hy
  have hyeven := Nat.dvd_iff_mod_eq_zero.mp hy2
  have hylt := ZMod.val_lt y
  have hnpos := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  let a : ZMod (2 * n) := (y.val / 2 : ℕ)
  let b : ZMod (2 * n) := (y.val / 2 + n : ℕ)
  have ha : a.val = y.val / 2 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = y.val / 2 + n := ZMod.val_natCast_of_lt (by omega)
  have hab : a ≠ b := by
    intro e
    have he := congrArg ZMod.val e
    omega
  have hpre (x : ZMod (2 * n)) : (2 : ZMod (2 * n)) * x = y ↔ x = a ∨ x = b := by
    rw [double_preimages hyeven, ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := a),
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := b), ha, hb]
  have heq : (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
      (2 : ZMod (2 * n)) * x = y)) = ({a, b} : Finset _).filter (CubeLayer k) := by
    ext x
    simp [hpre, and_comm]
  rw [heq, pair_filter_card hab]
  have hd (j : ℕ) (hj : j + 1 ≤ r) : 2 ^ j ∣ n := by
    have h : 2 ^ (j + 1) ∣ 2 * n := power_dvd.mpr hj
    rwa [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
  have hyval : y.val = 2 * (y.val / 2) := by omega
  by_cases hnext : k + 1 < r
  · rw [ite_eq_left hnext] at hy ⊢
    rw [hyval, pow_succ' 2 k, pow_succ' 2 (k + 1),
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hy
    have ha' : CubeLayer k a := by
      unfold CubeLayer
      rw [ite_eq_left (by omega : k < r), ha]
      exact hy
    have hb' : CubeLayer k b := by
      unfold CubeLayer
      rw [ite_eq_left (by omega : k < r), hb]
      refine ⟨dvd_add hy.1 (hd k (by omega)), fun h => ?_⟩
      exact hy.2 ((Nat.dvd_add_iff_left (hd (k + 1) (by omega))).mpr h)
    simp [ha', hb']
  · rw [ite_eq_right hnext] at hy ⊢
    have hswitch (j : ℕ) (hj : j + 1 = r) :
        (2 ^ j ∣ a.val) ∧ (2 ^ j ∣ b.val) ∧
          ((2 ^ (j + 1) ∣ a.val) ↔ ¬ 2 ^ (j + 1) ∣ b.val) := by
      let d := 2 ^ j
      have hdn : d ∣ n := hd j (by omega)
      have hda : d ∣ a.val := by
        rw [← hj, pow_succ', hyval, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hy
        exact ha ▸ hy
      have hn2 : ¬ 2 * d ∣ n := by
        intro hh
        have hpow : 2 ^ (j + 1 + 1) ∣ 2 * n := by
          rw [pow_succ' 2 (j + 1), pow_succ' 2 j]
          exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2) |>.mpr hh
        have hle := power_dvd.mp hpow
        omega
      obtain ⟨s, hs⟩ := hda
      obtain ⟨t, ht⟩ := hdn
      have hdb : b.val = d * (s + t) := by rw [hb, ← ha, hs, ht, Nat.mul_add]
      have hdpos : d ≠ 0 := by simp [d]
      have htodd : t % 2 = 1 := by
        rw [ht, parity_quotient d t hdpos] at hn2
        omega
      refine ⟨⟨s, hs⟩, ⟨s + t, hdb⟩, ?_⟩
      rw [pow_succ' 2 j, hs, hdb, parity_quotient d s hdpos, parity_quotient d (s + t) hdpos]
      omega
    have hcases : CubeLayer k a ↔ ¬ CubeLayer k b := by
      by_cases hk' : k < r
      · obtain ⟨ha', hb', hs⟩ := hswitch k (by omega)
        unfold CubeLayer
        rw [ite_eq_left hk', ite_eq_left hk', and_iff_right ha', and_iff_right hb']
        tauto
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have hh : j + 1 = r := hj.symm
        obtain ⟨_, _, hs⟩ := hswitch j hh
        unfold CubeLayer
        rw [ite_eq_right hk', ite_eq_right hk']
        change (2 ^ r ∣ a.val) ↔ ¬ 2 ^ r ∣ b.val
        rwa [← hh]
    by_cases h : CubeLayer k b
    · have ha' : ¬ CubeLayer k a := fun e => hcases.mp e h
      simp [ha', h]
    · have ha' := hcases.mpr h
      simp [ha', h]

private theorem odd_card {n : ℕ} [NeZero (2 * n)] :
    (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card = n := by
  classical
  conv_rhs => rw [← Finset.card_range n]
  symm
  let f := fun i : ℕ => (↑(2 * i + 1) : ZMod (2 * n))
  have hf (i : ℕ) (hi : i < n) : (f i).val = 2 * i + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  apply Finset.card_nbij f
  · intro i hi
    have hin := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (layer_zero _).mpr (by rw [hf i hin]; omega)⟩
  · intro i hi j hj h
    have e := congrArg ZMod.val h
    rw [hf i (Finset.mem_range.mp hi), hf j (Finset.mem_range.mp hj)] at e
    omega
  · intro x hx
    have ho := (layer_zero x).mp (Finset.mem_filter.mp hx).2
    have hlt := ZMod.val_lt x
    have hi : x.val / 2 < n := by omega
    refine ⟨x.val / 2, Finset.mem_range.mpr hi, (ZMod.val_injective (2 * n)) ?_⟩
    rw [hf _ hi]
    omega

private theorem add_even {n : ℕ} [NeZero (2 * n)] (x a : ZMod (2 * n))
    (ha : a.val % 2 = 0) :
    CubeLayer 0 (x + a) ↔ CubeLayer 0 x := by
  rw [layer_zero, layer_zero, ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

private theorem odd_translate_count {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n)))
    (a : ZMod (2 * n)) (ha : a.val % 2 = 0) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ x + a ∈ A)).card =
      (A.filter (CubeLayer 0)).card := by
  classical
  apply Finset.card_nbij (fun x => x + a)
  · intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hh.2, (add_even x a ha).mpr hh.1⟩
  · intro x _ y _ e
    exact add_right_cancel e
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨y - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y a⟩
    exact ⟨(add_even (y - a) a ha).mp (by simpa using hy'.2), by simpa using hy'.1⟩

private theorem density_eq {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n))) (i : ℕ) :
    CubeLayerDensity A i = ((A.filter (CubeLayer i)).card : ℝ) /
      (Finset.univ.filter (CubeLayer (m := 2 * n) i)).card := by
  classical
  unfold CubeLayerDensity
  congr 1 <;> congr 1 <;> congr 1 <;> apply Finset.filter_congr_decidable

private theorem no_even_pair {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) (hA : ProjectiveCubeFree A)
    (hden : 2 / 3 ≤ CubeLayerDensity A 0) (x : ZMod (2 * n)) (hx : x.val % 2 = 0) :
    ¬ (x ∈ A ∧ (2 : ZMod (2 * n)) * x ∈ A) := by
  classical
  rintro ⟨hxA, hx₂A⟩
  have hx₂ : ((2 : ZMod (2 * n)) * x).val % 2 = 0 := by rw [double_val]; omega
  have hn := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [density_eq, odd_card] at hden
  have hre := (le_div_iff₀ hnR).mp hden
  have hreal : (2 : ℝ) * n ≤ 3 * ((A.filter (CubeLayer 0)).card : ℝ) := by linarith
  have hnat : 2 * n ≤ 3 * (A.filter (CubeLayer 0)).card := by exact_mod_cast hreal
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) 0)
  let I : ZMod (2 * n) → ℕ := fun z => if z ∈ A then 1 else 0
  have hpoint (z : ZMod (2 * n)) : I z + I (z + x) + I (z + 2 * x) ≤ 2 := by
    have hcube : z ∈ A → z + x ∈ A → z + 2 * x ∈ A → False := by
      intro hz hzx hzx₂
      apply hA
      refine ⟨z, x, x, hz, hxA, hxA, hzx, hzx, ?_, ?_⟩
      · simpa only [two_mul] using hx₂A
      · simpa only [two_mul, add_assoc] using hzx₂
    unfold I
    by_cases hz : z ∈ A <;> by_cases hzx : z + x ∈ A <;>
      by_cases hzx₂ : z + 2 * x ∈ A <;>
      simp_all
  have hsum := Finset.sum_le_sum (s := L) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcount (a : ZMod (2 * n)) (ha : a.val % 2 = 0) :
      (∑ z ∈ L, I (z + a)) = (A.filter (CubeLayer 0)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
    exact odd_translate_count A a ha
  have hc0 : (∑ z ∈ L, I z) = (A.filter (CubeLayer 0)).card := by
    simpa only [add_zero] using hcount 0 (by simp)
  rw [hc0, hcount x hx, hcount (2 * x) hx₂, Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  change _ ≤ (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card * 2 at hsum
  rw [odd_card] at hsum
  apply h₃
  exact ⟨(A.filter (CubeLayer 0)).card, by omega⟩

private theorem layer_nonempty {n k : ℕ} [NeZero (2 * n)] :
    0 < (Finset.univ.filter (CubeLayer (m := 2 * n) k)).card := by
  classical
  apply Finset.card_pos.mpr
  by_cases hk : k < padicValNat 2 (2 * n)
  · have hdiv : 2 ^ (k + 1) ∣ 2 * n := power_dvd.mpr (by omega)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (2 * n))) hdiv
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    rw [pow_succ'] at hle
    let a : ZMod (2 * n) := ((2 : ℕ) ^ k : ℕ)
    have hva : a.val = 2 ^ k := ZMod.val_natCast_of_lt (by omega)
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold CubeLayer
    rw [ite_eq_left hk, hva]
    exact ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt hpos (by rw [pow_succ']; omega)⟩
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [CubeLayer, hk]

private theorem even_layer {n k : ℕ} [NeZero (2 * n)] (hk : 1 ≤ k)
    (hr : k ≤ padicValNat 2 (2 * n)) {x : ZMod (2 * n)} (hx : CubeLayer k x) :
    x.val % 2 = 0 := by
  apply Nat.dvd_iff_mod_eq_zero.mp
  unfold CubeLayer at hx
  dsimp only at hx
  split at hx
  · exact (Nat.pow_dvd_pow 2 hk).trans (by simpa using hx.1)
  · exact (Nat.pow_dvd_pow 2 (hk.trans hr)).trans (by simpa using hx)

private theorem count_double {n k : ℕ} [NeZero (2 * n)]
    (hk : k ≤ padicValNat 2 (2 * n)) (A : Finset (ZMod (2 * n))) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).card =
      (A.filter (CubeLayer (k + 1))).card *
        (if k + 1 < padicValNat 2 (2 * n) then 2 else 1) := by
  classical
  have hmaps : Set.MapsTo (fun x : ZMod (2 * n) => (2 : ZMod (2 * n)) * x)
      ↑(Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
        (2 : ZMod (2 * n)) * x ∈ A)) ↑(A.filter (CubeLayer (k + 1))) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, double_maps hk hx'.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_const_nat
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  have heq : (((Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).filter (fun x => (2 : ZMod (2 * n)) * x = y))) =
      Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧
        (2 : ZMod (2 * n)) * x = y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ hy'.1⟩, e⟩⟩
  rw [heq, root_layer_count hk hy'.2]

private theorem adjacent_count {n k : ℕ} [NeZero (2 * n)]
    (hk : 1 ≤ k) (hr : k ≤ padicValNat 2 (2 * n)) (A : Finset (ZMod (2 * n)))
    (hpair : ∀ x : ZMod (2 * n), x.val % 2 = 0 → ¬ (x ∈ A ∧ (2 : ZMod (2 * n)) * x ∈ A)) :
    (A.filter (CubeLayer k)).card + (A.filter (CubeLayer (k + 1))).card *
        (if k + 1 < padicValNat 2 (2 * n) then 2 else 1) ≤
      (Finset.univ.filter (CubeLayer (m := 2 * n) k)).card := by
  classical
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) k)
  let I : ZMod (2 * n) → ℕ := fun x => if x ∈ A then 1 else 0
  have hpoint (x : ZMod (2 * n)) (hx : x ∈ L) : I x + I (2 * x) ≤ 1 := by
    have h := hpair x (even_layer hk hr (Finset.mem_filter.mp hx).2)
    unfold I
    by_cases h₁ : x ∈ A <;> by_cases h₂ : (2 : ZMod (2 * n)) * x ∈ A <;> simp_all
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hcount (f : ZMod (2 * n) → ZMod (2 * n)) :
      (∑ x ∈ L, I (f x)) =
        (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer k x ∧ f x ∈ A)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  have hc0 : (∑ x ∈ L, I x) = (A.filter (CubeLayer k)).card := by
    change (∑ x ∈ L, I (id x)) = _
    rw [hcount id]
    congr 1
    ext x
    simp [and_comm]
  rw [hc0, hcount (fun x => 2 * x), count_double hr A,
    Finset.sum_const_nat (fun _ _ => rfl), mul_one] at hsum
  exact hsum

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m _ hm h₃ A hA hden k hk hr
  obtain ⟨n, hn⟩ := hm
  have hmn : m = 2 * n := by omega
  clear hn
  subst m
  let L₀ := (Finset.univ.filter (CubeLayer (m := 2 * n) k)).card
  let L₁ := (Finset.univ.filter (CubeLayer (m := 2 * n) (k + 1))).card
  let c : ℕ := if k + 1 < padicValNat 2 (2 * n) then 2 else 1
  have hcards : L₀ = L₁ * c := by
    simpa [L₀, L₁, c] using count_double hr (Finset.univ : Finset (ZMod (2 * n)))
  have hL₀ : 0 < (L₀ : ℝ) := by
    exact_mod_cast (layer_nonempty (n := n) (k := k))
  have hL₁ : 0 < (L₁ : ℝ) := by
    exact_mod_cast (layer_nonempty (n := n) (k := k + 1))
  have hc : 0 < c := by unfold c; split <;> decide
  have hcr : 0 < (c : ℝ) := by exact_mod_cast hc
  have hrCards : (L₀ : ℝ) = (L₁ : ℝ) * (c : ℝ) := by exact_mod_cast hcards
  have hraw : ((A.filter (CubeLayer k)).card : ℝ) +
      ((A.filter (CubeLayer (k + 1))).card : ℝ) * (c : ℝ) ≤ (L₀ : ℝ) := by
    exact_mod_cast adjacent_count hk hr A (no_even_pair h₃ A hA hden)
  rw [density_eq, density_eq]
  change ((A.filter (CubeLayer k)).card : ℝ) / L₀ +
    ((A.filter (CubeLayer (k + 1))).card : ℝ) / L₁ ≤ 1
  have hrewrite : ((A.filter (CubeLayer (k + 1))).card : ℝ) / L₁ =
      (((A.filter (CubeLayer (k + 1))).card : ℝ) * (c : ℝ)) / L₀ := by
    rw [hrCards]
    field_simp
  rw [hrewrite, ← add_div]
  exact (div_le_iff₀ hL₀).mpr (by simpa only [one_mul] using hraw)
