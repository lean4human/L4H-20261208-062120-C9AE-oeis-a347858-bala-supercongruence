import Mathlib
import Target

open scoped BigOperators

-- Sections 3 and 4 and the outline of the main proof adapt the accepted solution by
-- McBMcResearch for the sibling topic C9AA (CC BY 4.0, merge c39c149f):
-- https://github.com/lean4human/L4H-20261208-062000-C9AA-oeis-a347854-bala-supercongruence/pull/2

-- 1. Gamma ratio identity
private lemma BalaC9AE.gamma_rising (x : ℝ) (hx : 0 < x) :
    ∀ m : ℕ, Real.Gamma (x + (m : ℝ)) =
      (∏ j ∈ Finset.range m, (x + (j : ℝ))) * Real.Gamma x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < x + (m : ℝ) := by positivity
    have h1 : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one hpos.ne', ih, Finset.prod_range_succ]
    ring

private lemma BalaC9AE.gamma_ratio (m : ℕ) :
    Real.Gamma (1 + (m : ℝ) / 2) / Real.Gamma (1 + 9 * (m : ℝ) / 2) =
      (2 : ℝ) ^ (4 * m) / ((∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j) : ℕ) : ℝ) := by
  have hx : 0 < 1 + (m : ℝ) / 2 := by positivity
  have hGamma_pos : 0 < Real.Gamma (1 + (m : ℝ) / 2) := Real.Gamma_pos_of_pos hx
  have h5 : 1 + 9 * (m : ℝ) / 2 = (1 + (m : ℝ) / 2) + ((4 * m : ℕ) : ℝ) := by
    push_cast; ring
  rw [h5, BalaC9AE.gamma_rising (1 + (m : ℝ) / 2) hx (4 * m)]
  have hprod : (∏ j ∈ Finset.range (4 * m), (1 + (m : ℝ) / 2 + (j : ℝ))) =
      ((∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j) : ℕ) : ℝ) / (2 : ℝ) ^ (4 * m) := by
    have h1 : ∀ j : ℕ, (1 + (m : ℝ) / 2 + (j : ℝ)) = ((m + 2 * (j + 1) : ℕ) : ℝ) / 2 := by
      intro j; push_cast; ring
    simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [Nat.cast_prod]
    apply Finset.prod_bij (fun j _ => j + 1)
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j1 _ j2 _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hprod]
  have hden_pos : (0 : ℝ) < ((∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun j hj => by
      have := (Finset.mem_Icc.mp hj).1; omega)
  have h2_ne : (2 : ℝ) ^ (4 * m) ≠ 0 := by positivity
  field_simp [hGamma_pos.ne', hden_pos.ne', h2_ne]

-- 2. Integrality by Legendre's formula
private lemma BalaC9AE.prod_shift_factorial (r : ℕ) : ∀ s : ℕ,
    (∏ j ∈ Finset.Icc 1 s, (r + j)) * r.factorial = (r + s).factorial := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_right_comm, ih,
      show r + (s + 1) = (r + s) + 1 by omega, Nat.factorial_succ]
    ring

private lemma BalaC9AE.prod_Icc_two_mul (a : ℕ) : ∀ L : ℕ,
    (∏ j ∈ Finset.Icc 1 L, (a + 2 * j)) * (∏ j ∈ Finset.Icc 1 L, (a + 2 * j - 1)) =
      ∏ i ∈ Finset.Icc 1 (2 * L), (a + i) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      show 2 * (L + 1) = (2 * L + 1) + 1 by ring, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ← ih]
    have h1 : a + (2 * L + 1 + 1) - 1 = a + (2 * L + 1) := by omega
    rw [h1]; ring

private lemma BalaC9AE.fact_dvd (a b c d e : ℕ)
    (h : ∀ Q : ℕ, 0 < Q → a / Q + b / Q + c / Q ≤ d / Q + e / Q) :
    a.factorial * b.factorial * c.factorial ∣ d.factorial * e.factorial := by
  have hA : a.factorial * b.factorial * c.factorial ≠ 0 := by positivity
  have hB : d.factorial * e.factorial ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hA hB]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    simp only [Nat.factorization_def _ hq]
    rw [padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity)]
    have hlog : ∀ x : ℕ, x < a + b + c + d + e + 1 →
        Nat.log q x < a + b + c + d + e + 1 :=
      fun x hx => lt_of_le_of_lt (Nat.log_le_self q x) hx
    rw [padicValNat_factorial (hlog a (by omega)), padicValNat_factorial (hlog b (by omega)),
      padicValNat_factorial (hlog c (by omega)), padicValNat_factorial (hlog d (by omega)),
      padicValNat_factorial (hlog e (by omega))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact h (q ^ i) (pow_pos hq.pos i)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma BalaC9AE.div_swap (N Q c x : ℕ) (h : N / c = x) : N / Q / c = x / Q := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm Q c, ← Nat.div_div_eq_div_mul, h]

private lemma BalaC9AE.even_dvd (r : ℕ) :
    (6 * r).factorial * (4 * r).factorial * (9 * r).factorial ∣
      (18 * r).factorial * r.factorial := by
  apply BalaC9AE.fact_dvd
  intro Q _
  rw [← BalaC9AE.div_swap (36 * r) Q 6 (6 * r) (by omega),
    ← BalaC9AE.div_swap (36 * r) Q 9 (4 * r) (by omega),
    ← BalaC9AE.div_swap (36 * r) Q 4 (9 * r) (by omega),
    ← BalaC9AE.div_swap (36 * r) Q 2 (18 * r) (by omega),
    ← BalaC9AE.div_swap (36 * r) Q 36 r (by omega)]
  generalize 36 * r / Q = t
  omega

private lemma BalaC9AE.odd_dvd (r : ℕ) :
    (3 * (2 * r + 1)).factorial * (2 * (2 * r + 1)).factorial * r.factorial ∣
      (r + 4 * (2 * r + 1)).factorial * (2 * r + 1).factorial := by
  apply BalaC9AE.fact_dvd
  intro Q _
  rw [← BalaC9AE.div_swap (36 * r + 18) Q 6 (3 * (2 * r + 1)) (by omega),
    ← BalaC9AE.div_swap (36 * r + 18) Q 9 (2 * (2 * r + 1)) (by omega),
    ← BalaC9AE.div_swap (36 * r + 18) Q 36 r (by omega),
    ← BalaC9AE.div_swap (36 * r + 18) Q 4 (r + 4 * (2 * r + 1)) (by omega),
    ← BalaC9AE.div_swap (36 * r + 18) Q 18 (2 * r + 1) (by omega)]
  generalize (36 * r + 18) / Q = t
  omega

private lemma BalaC9AE.int_dvd (m : ℕ) :
    (3 * m).factorial * (2 * m).factorial * (∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j)) ∣
      (9 * m).factorial * 2 ^ (4 * m) := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hP : (∏ j ∈ Finset.Icc 1 (4 * (2 * r)), (2 * r + 2 * j)) * r.factorial =
        2 ^ (8 * r) * (9 * r).factorial := by
      have h1 : ∏ j ∈ Finset.Icc 1 (4 * (2 * r)), (2 * r + 2 * j) =
          ∏ j ∈ Finset.Icc 1 (8 * r), 2 * (r + j) := by
        rw [show 4 * (2 * r) = 8 * r by ring]
        apply Finset.prod_congr rfl; intro j _; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, mul_assoc,
        BalaC9AE.prod_shift_factorial r (8 * r),
        show 8 * r + 1 - 1 = 8 * r by omega, show r + 8 * r = 9 * r by ring]
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos r)
    have e1 : (3 * (2 * r)).factorial * (2 * (2 * r)).factorial *
        (∏ j ∈ Finset.Icc 1 (4 * (2 * r)), (2 * r + 2 * j)) * r.factorial =
        2 ^ (8 * r) * ((6 * r).factorial * (4 * r).factorial * (9 * r).factorial) := by
      rw [mul_assoc _ (∏ j ∈ Finset.Icc 1 (4 * (2 * r)), (2 * r + 2 * j)), hP,
        show 3 * (2 * r) = 6 * r by ring, show 2 * (2 * r) = 4 * r by ring]
      ring
    have e2 : (9 * (2 * r)).factorial * 2 ^ (4 * (2 * r)) * r.factorial =
        2 ^ (8 * r) * ((18 * r).factorial * r.factorial) := by
      rw [show 9 * (2 * r) = 18 * r by ring, show 4 * (2 * r) = 8 * r by ring]
      ring
    rw [e1, e2]
    exact mul_dvd_mul_left _ (BalaC9AE.even_dvd r)
  · set m := 2 * r + 1 with hm
    have hE : ∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j - 1) =
        2 ^ (4 * m) * ∏ j ∈ Finset.Icc 1 (4 * m), (r + j) := by
      have h1 : ∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j - 1) =
          ∏ j ∈ Finset.Icc 1 (4 * m), 2 * (r + j) := by
        apply Finset.prod_congr rfl; intro j hj
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show 4 * m + 1 - 1 = 4 * m by omega]
    have hK : (∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j)) *
        (2 ^ (4 * m) * (r + 4 * m).factorial * m.factorial) =
        (9 * m).factorial * r.factorial := by
      have h2 := BalaC9AE.prod_Icc_two_mul m (4 * m)
      have h3 := BalaC9AE.prod_shift_factorial m (2 * (4 * m))
      have h4 := BalaC9AE.prod_shift_factorial r (4 * m)
      rw [hE] at h2
      rw [show m + 2 * (4 * m) = 9 * m by ring] at h3
      rw [← h3, ← h2, ← h4]
      ring
    have hX : 0 < 2 ^ (4 * m) * (r + 4 * m).factorial * m.factorial := by positivity
    apply Nat.dvd_of_mul_dvd_mul_right hX
    have e1 : (3 * m).factorial * (2 * m).factorial *
        (∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j)) *
          (2 ^ (4 * m) * (r + 4 * m).factorial * m.factorial) =
        (9 * m).factorial * ((3 * m).factorial * (2 * m).factorial * r.factorial) := by
      rw [mul_assoc _ (∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j)), hK]
      ring
    have e2 : (9 * m).factorial * 2 ^ (4 * m) *
          (2 ^ (4 * m) * (r + 4 * m).factorial * m.factorial) =
        (9 * m).factorial * (2 ^ (8 * m) * ((r + 4 * m).factorial * m.factorial)) := by
      rw [show 8 * m = 4 * m + 4 * m by ring, pow_add]
      ring
    rw [e1, e2]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (BalaC9AE.odd_dvd r) _)

-- 3. Supercongruence core in ZMod (p ^ (3 * k))
private lemma BalaC9AE.prod_one_add_mul_two {R : Type*} [CommRing R]
    (S : Finset ℕ) (f : ℕ → R) (α : R) (hα : α ^ 3 = 0) :
    2 * (∏ i ∈ S, (1 + α * f i)) =
      2 + 2 * α * (∑ i ∈ S, f i) + α ^ 2 * ((∑ i ∈ S, f i) ^ 2 - ∑ i ∈ S, f i ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : 2 * ((1 + α * f a) * ∏ i ∈ s, (1 + α * f i)) =
        (1 + α * f a) * (2 * ∏ i ∈ s, (1 + α * f i)) := by ring
    rw [h1, ih]
    have hcube : α ^ 3 * (f a * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2)) = 0 := by
      rw [hα, zero_mul]
    linear_combination hcube

private lemma BalaC9AE.sum_inv_sq_zmod (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ i ∈ (Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i),
      ((i : ZMod (p ^ k))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hsplit : ∑ i ∈ (Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i),
      ((i : ZMod (p ^ k))⁻¹) ^ 2 =
      (n : ZMod (p ^ k)) * ∑ i ∈ (Finset.Icc 1 (p ^ k)).filter (fun i => ¬ p ∣ i),
        ((i : ZMod (p ^ k))⁻¹) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hdisj : Disjoint
          ((Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i))
          ((Finset.Icc (n * p ^ k + 1) ((n + 1) * p ^ k)).filter (fun i => ¬ p ∣ i)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : (Finset.Icc 1 ((n + 1) * p ^ k)).filter (fun i => ¬ p ∣ i) =
          ((Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i)) ∪
          ((Finset.Icc (n * p ^ k + 1) ((n + 1) * p ^ k)).filter (fun i => ¬ p ∣ i)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        have hpos : 0 < p ^ k := pow_pos hp.pos k
        constructor
        · rintro ⟨⟨h1, h2⟩, hnd⟩
          by_cases hle : x ≤ n * p ^ k
          · exact Or.inl ⟨⟨h1, hle⟩, hnd⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hnd⟩
        · rintro (⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩)
          · exact ⟨⟨h1, by nlinarith⟩, hnd⟩
          · exact ⟨⟨by omega, h2⟩, hnd⟩
      rw [hunion, Finset.sum_union hdisj, ih]
      have hshift : ∑ i ∈ (Finset.Icc (n * p ^ k + 1) ((n + 1) * p ^ k)).filter (fun i => ¬ p ∣ i),
          ((i : ZMod (p ^ k))⁻¹) ^ 2 =
          ∑ i ∈ (Finset.Icc 1 (p ^ k)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ k))⁻¹) ^ 2 := by
        apply Finset.sum_bij (fun i _ => i - n * p ^ k)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
          have hstep : (n + 1) * p ^ k = n * p ^ k + p ^ k := by ring
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro hdvd
          apply hi.2
          have hp_pk : p ∣ n * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
          have heq : i = n * p ^ k + (i - n * p ^ k) := by omega
          rw [heq]; exact dvd_add hp_pk hdvd
        · intro i1 hi1 i2 hi2 heq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          have hstep : (n + 1) * p ^ k = n * p ^ k + p ^ k := by ring
          refine ⟨n * p ^ k + j, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro hdvd
          apply hj.2
          have hp_pk : p ∣ n * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
          exact (Nat.dvd_add_right hp_pk).mp hdvd
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi
          have hcast : ((i : ℕ) : ZMod (p ^ k)) = ((i - n * p ^ k : ℕ) : ZMod (p ^ k)) := by
            have heq : i = (i - n * p ^ k) + n * p ^ k := by omega
            conv_lhs => rw [heq]
            simp
          rw [hcast]
      rw [hshift]; push_cast; ring
  rw [hsplit]
  suffices hblock : ∑ i ∈ (Finset.Icc 1 (p ^ k)).filter (fun i => ¬ p ∣ i),
      ((i : ZMod (p ^ k))⁻¹) ^ 2 = 0 by
    rw [hblock, mul_zero]
  have hbij : ∑ i ∈ (Finset.Icc 1 (p ^ k)).filter (fun i => ¬ p ∣ i),
      ((i : ZMod (p ^ k))⁻¹) ^ 2 =
      ∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))) ^ 2 := by
    apply Finset.sum_bij (fun i hi =>
      (ZMod.unitOfCoprime i (by
        simp only [Finset.mem_filter] at hi
        exact ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right k))⁻¹)
    · intro _ _; exact Finset.mem_univ _
    · intro i1 hi1 i2 hi2 heq
      have h1 := inv_inj.mp heq
      have hval : ((i1 : ZMod (p ^ k))) = ((i2 : ZMod (p ^ k))) := by
        simpa [ZMod.coe_unitOfCoprime] using congr_arg Units.val h1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
      have hlt1 : i1 < p ^ k := by
        by_contra hge
        have : i1 = p ^ k := by omega
        subst this; exact hi1.2 (dvd_pow_self p hk.ne')
      have hlt2 : i2 < p ^ k := by
        by_contra hge
        have : i2 = p ^ k := by omega
        subst this; exact hi2.2 (dvd_pow_self p hk.ne')
      have hmod := (ZMod.natCast_eq_natCast_iff' i1 i2 (p ^ k)).mp hval
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    · intro u _
      let j := (u⁻¹ : (ZMod (p ^ k))ˣ).val.val
      have hj_lt : j < p ^ k := ZMod.val_lt _
      have hj_cop : Nat.Coprime j (p ^ k) := by
        have hu : IsUnit (j : ZMod (p ^ k)) := by
          simp only [j, ZMod.natCast_zmod_val]; exact Units.isUnit _
        exact (ZMod.isUnit_iff_coprime j (p ^ k)).mp hu
      have hj_ndvd : ¬ p ∣ j := by
        intro hdvd
        have h1 : p ∣ Nat.gcd j (p ^ k) := Nat.dvd_gcd hdvd (dvd_pow_self p hk.ne')
        rw [hj_cop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        rw [this] at hj_ndvd; exact hj_ndvd (dvd_zero p)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj_pos, hj_lt.le⟩, hj_ndvd⟩, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      simp only [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime]
      have hj_cast : (j : ZMod (p ^ k)) = ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
        dsimp [j]; exact ZMod.natCast_zmod_val _
      rw [hj_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · intro i hi
      have hcop : Nat.Coprime i (p ^ k) := by
        simp only [Finset.mem_filter] at hi
        exact ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right k
      have hu : IsUnit (i : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime i (p ^ k)).mpr hcop
      have hinv_eq : (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
          (i : ZMod (p ^ k))⁻¹ := by
        apply hu.mul_left_cancel
        have h1 : (i : ZMod (p ^ k)) * (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
          rw [← ZMod.coe_unitOfCoprime i hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, ZMod.mul_inv_of_unit _ hu]
      rw [hinv_eq]
  rw [hbij]
  have hcop2 : Nat.Coprime 2 (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right k
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop2
  have h4sum : (4 : ZMod (p ^ k)) * ∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))) ^ 2 =
      ∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ u : (ZMod (p ^ k))ˣ, (4 : ZMod (p ^ k)) * ((u : ZMod (p ^ k))) ^ 2 =
        (((u2 * u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) ^ 2 := by
      intro u
      simp only [Units.val_mul, u2, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
      ring
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.mulLeft u2) (fun u : (ZMod (p ^ k))ˣ => ((u : ZMod (p ^ k))) ^ 2)
  have h3sum : (3 : ZMod (p ^ k)) * ∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))) ^ 2 = 0 := by
    linear_combination h4sum
  have hcop3 : Nat.Coprime 3 (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right k
  have hu3 : IsUnit (3 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 3 (p ^ k)).mpr hcop3
  exact hu3.mul_right_eq_zero.mp h3sum

private lemma BalaC9AE.sum_inv_zmod (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ i ∈ (Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i),
      (i : ZMod (p ^ (2 * k)))⁻¹ = 0 := by
  have : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero (2 * k) hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set M := n * p ^ k
  set S := (Finset.Icc 1 M).filter (fun i => ¬ p ∣ i)
  have hpair : ∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ =
      ∑ i ∈ S, ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by
    apply Finset.sum_bij (fun i _ => M - i)
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      have hilt : i < M := by
        by_contra hge
        have : i = M := by omega
        subst this
        exact hi.2 (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdvd
      apply hi.2
      have hpM : p ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
      have heq : M = (M - i) + i := by omega
      rw [heq] at hpM
      exact (Nat.dvd_add_right hdvd).mp hpM
    · intro i1 hi1 i2 hi2 heq
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
      omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
      have hjlt : j < M := by
        by_contra hge
        have : j = M := by omega
        subst this
        exact hj.2 (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n)
      refine ⟨M - j, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdvd
      apply hj.2
      have hpM : p ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
      have heq : M = (M - j) + j := by omega
      rw [heq] at hpM
      exact (Nat.dvd_add_right hdvd).mp hpM
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
      rw [Nat.sub_sub_self hi.1.2]
  have h2sum : (2 : ZMod (p ^ (2 * k))) * ∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ =
      (M : ZMod (p ^ (2 * k))) * ∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by
    have hadd : (2 : ZMod (p ^ (2 * k))) * ∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ =
        (∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹) + (∑ i ∈ S, ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by
      rw [← hpair]; ring
    rw [hadd, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
    have hcop_i : Nat.Coprime i (p ^ (2 * k)) :=
      ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (2 * k)
    have hnd_mi : ¬ p ∣ M - i := by
      intro hdvd
      apply hi.2
      have hpM : p ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
      have heq : M = (M - i) + i := by omega
      rw [heq] at hpM
      exact (Nat.dvd_add_right hdvd).mp hpM
    have hcop_mi : Nat.Coprime (M - i) (p ^ (2 * k)) :=
      ((hp.coprime_iff_not_dvd).mpr hnd_mi).symm.pow_right (2 * k)
    have hmul_i : (i : ZMod (p ^ (2 * k))) * (i : ZMod (p ^ (2 * k)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i _).mpr hcop_i)
    have hmul_mi : ((M - i : ℕ) : ZMod (p ^ (2 * k))) * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (M - i) _).mpr hcop_mi)
    have hsum_cast : (i : ZMod (p ^ (2 * k))) + ((M - i : ℕ) : ZMod (p ^ (2 * k))) = (M : ZMod (p ^ (2 * k))) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hi.1.2]
    calc (i : ZMod (p ^ (2 * k)))⁻¹ + ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹
        = (i : ZMod (p ^ (2 * k)))⁻¹ * (((M - i : ℕ) : ZMod (p ^ (2 * k))) * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) +
          ((i : ZMod (p ^ (2 * k))) * (i : ZMod (p ^ (2 * k)))⁻¹) * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by
          rw [hmul_mi, hmul_i, mul_one, one_mul]
      _ = ((i : ZMod (p ^ (2 * k))) + ((M - i : ℕ) : ZMod (p ^ (2 * k)))) *
          ((i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by ring
      _ = (M : ZMod (p ^ (2 * k))) * ((i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by
          rw [hsum_cast]
  have hdvd_k : p ^ k ∣ p ^ (2 * k) := pow_dvd_pow p (by omega)
  let π : ZMod (p ^ (2 * k)) →+* ZMod (p ^ k) := ZMod.castHom hdvd_k (ZMod (p ^ k))
  have hproj : π (∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) = 0 := by
    rw [map_sum]
    have hterm : ∀ i ∈ S, π ((i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) =
        - (((i : ZMod (p ^ k))⁻¹) ^ 2) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
      have hcop_i : Nat.Coprime i (p ^ (2 * k)) :=
        ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (2 * k)
      have hcop_ik : Nat.Coprime i (p ^ k) :=
        ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right k
      have hnd_mi : ¬ p ∣ M - i := by
        intro hdvd
        apply hi.2
        have hpM : p ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n
        have heq : M = (M - i) + i := by omega
        rw [heq] at hpM
        exact (Nat.dvd_add_right hdvd).mp hpM
      have hcop_mi : Nat.Coprime (M - i) (p ^ (2 * k)) :=
        ((hp.coprime_iff_not_dvd).mpr hnd_mi).symm.pow_right (2 * k)
      have hπ_i : π ((i : ZMod (p ^ (2 * k)))⁻¹) = (i : ZMod (p ^ k))⁻¹ := by
        have hu := (ZMod.isUnit_iff_coprime i (p ^ (2 * k))).mpr hcop_i
        have h1 : (i : ZMod (p ^ k)) * π ((i : ZMod (p ^ (2 * k)))⁻¹) = 1 := by
          have := congr_arg π (ZMod.mul_inv_of_unit _ hu)
          simpa [map_mul, map_natCast] using this
        have hu_k := (ZMod.isUnit_iff_coprime i (p ^ k)).mpr hcop_ik
        have h2 := ZMod.mul_inv_of_unit (i : ZMod (p ^ k)) hu_k
        exact hu_k.mul_left_cancel (h1.trans h2.symm)
      have hπ_mi : π (((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) = - (i : ZMod (p ^ k))⁻¹ := by
        have hu := (ZMod.isUnit_iff_coprime (M - i) (p ^ (2 * k))).mpr hcop_mi
        have hcast_mi : ((M - i : ℕ) : ZMod (p ^ k)) = - (i : ZMod (p ^ k)) := by
          have hsum : ((M - i : ℕ) : ZMod (p ^ k)) + (i : ZMod (p ^ k)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hi.1.2]
            simp [M]
          exact eq_neg_of_add_eq_zero_left hsum
        have h1 : (- (i : ZMod (p ^ k))) * π (((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹) = 1 := by
          have := congr_arg π (ZMod.mul_inv_of_unit _ hu)
          simpa [map_mul, map_natCast, hcast_mi] using this
        have hu_k := (ZMod.isUnit_iff_coprime i (p ^ k)).mpr hcop_ik
        have h2 : (- (i : ZMod (p ^ k))) * (- (i : ZMod (p ^ k))⁻¹) = 1 := by
          rw [neg_mul_neg]; exact ZMod.mul_inv_of_unit _ hu_k
        exact hu_k.neg.mul_left_cancel (h1.trans h2.symm)
      rw [map_mul, hπ_i, hπ_mi]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, BalaC9AE.sum_inv_sq_zmod p n k hp hp5 hk, neg_zero]
  set X := ∑ i ∈ S, (i : ZMod (p ^ (2 * k)))⁻¹ * ((M - i : ℕ) : ZMod (p ^ (2 * k)))⁻¹
  have hX_dvd : p ^ k ∣ X.val := by
    have h1 : ((X.val : ℕ) : ZMod (p ^ k)) = 0 := by
      have h := congr_arg π (ZMod.natCast_zmod_val X)
      rw [map_natCast, hproj] at h
      exact h
    exact (ZMod.natCast_eq_zero_iff X.val (p ^ k)).mp h1
  have hMX_zero : (M : ZMod (p ^ (2 * k))) * X = 0 := by
    rcases hX_dvd with ⟨c, hc⟩
    have hX_eq : X = ((p ^ k * c : ℕ) : ZMod (p ^ (2 * k))) := by
      rw [← hc, ZMod.natCast_zmod_val]
    rw [hX_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have heq : M * (p ^ k * c) = p ^ (2 * k) * (n * c) := by
      simp only [M]; rw [two_mul, pow_add]; ring
    rw [heq]; exact dvd_mul_right _ _
  rw [hMX_zero] at h2sum
  have hcop2 : Nat.Coprime 2 (p ^ (2 * k)) :=
    ((hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right (2 * k)
  have hu2 : IsUnit (2 : ZMod (p ^ (2 * k))) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop2
  exact hu2.mul_right_eq_zero.mp h2sum

private lemma BalaC9AE.prod_shift_zmod (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (t : ZMod (p ^ (3 * k))) :
    let S := (Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i)
    ∏ i ∈ S, ((i : ZMod (p ^ (3 * k))) + t * ((n * p ^ k : ℕ) : ZMod (p ^ (3 * k)))) =
      ∏ i ∈ S, (i : ZMod (p ^ (3 * k))) := by
  intro S
  have : NeZero (p ^ (3 * k)) := ⟨pow_ne_zero (3 * k) hp.ne_zero⟩
  have : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero (2 * k) hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set M := n * p ^ k
  set α : ZMod (p ^ (3 * k)) := t * (M : ZMod (p ^ (3 * k)))
  have hfactor : ∏ i ∈ S, ((i : ZMod (p ^ (3 * k))) + α) =
      (∏ i ∈ S, (i : ZMod (p ^ (3 * k)))) * ∏ i ∈ S, (1 + α * (i : ZMod (p ^ (3 * k)))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [S, Finset.mem_filter] at hi
    have hcop : Nat.Coprime i (p ^ (3 * k)) :=
      ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (3 * k)
    have hmul : (i : ZMod (p ^ (3 * k))) * (i : ZMod (p ^ (3 * k)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i _).mpr hcop)
    calc (i : ZMod (p ^ (3 * k))) + α
        = (i : ZMod (p ^ (3 * k))) + α * ((i : ZMod (p ^ (3 * k))) * (i : ZMod (p ^ (3 * k)))⁻¹) := by
          rw [hmul, mul_one]
      _ = (i : ZMod (p ^ (3 * k))) * (1 + α * (i : ZMod (p ^ (3 * k)))⁻¹) := by ring
  rw [hfactor]
  suffices h1 : ∏ i ∈ S, (1 + α * (i : ZMod (p ^ (3 * k)))⁻¹) = 1 by
    rw [h1, mul_one]
  have hα3 : α ^ 3 = 0 := by
    have hM3 : ((M : ZMod (p ^ (3 * k)))) ^ 3 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have : M ^ 3 = p ^ (3 * k) * n ^ 3 := by
        simp only [M]; rw [mul_pow, ← pow_mul, mul_comm k 3]; ring
      rw [this]; exact dvd_mul_right _ _
    simp only [α, mul_pow, hM3, mul_zero]
  have hexp := BalaC9AE.prod_one_add_mul_two S (fun i => (i : ZMod (p ^ (3 * k)))⁻¹) α hα3
  have hα_s1 : α * ∑ i ∈ S, (i : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
    have hdvd : p ^ (2 * k) ∣ p ^ (3 * k) := pow_dvd_pow p (by omega)
    let π2 : ZMod (p ^ (3 * k)) →+* ZMod (p ^ (2 * k)) := ZMod.castHom hdvd (ZMod (p ^ (2 * k)))
    set s1 := ∑ i ∈ S, (i : ZMod (p ^ (3 * k)))⁻¹
    have hπ2 : π2 s1 = 0 := by
      rw [map_sum]
      have hterm : ∀ i ∈ S, π2 ((i : ZMod (p ^ (3 * k)))⁻¹) = (i : ZMod (p ^ (2 * k)))⁻¹ := by
        intro i hi
        simp only [S, Finset.mem_filter] at hi
        have hcop3 := ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (3 * k)
        have hcop2 := ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (2 * k)
        have hu3 := (ZMod.isUnit_iff_coprime i (p ^ (3 * k))).mpr hcop3
        have hu2 := (ZMod.isUnit_iff_coprime i (p ^ (2 * k))).mpr hcop2
        have h1 : (i : ZMod (p ^ (2 * k))) * π2 ((i : ZMod (p ^ (3 * k)))⁻¹) = 1 := by
          have := congr_arg π2 (ZMod.mul_inv_of_unit _ hu3)
          simpa [map_mul, map_natCast] using this
        exact hu2.mul_left_cancel (h1.trans (ZMod.mul_inv_of_unit _ hu2).symm)
      rw [Finset.sum_congr rfl hterm]
      exact BalaC9AE.sum_inv_zmod p n k hp hp5 hk
    have hdvd_s1 : p ^ (2 * k) ∣ s1.val := by
      have hcast : ((s1.val : ℕ) : ZMod (p ^ (2 * k))) = 0 := by
        have h := congr_arg π2 (ZMod.natCast_zmod_val s1)
        rw [map_natCast, hπ2] at h
        exact h
      exact (ZMod.natCast_eq_zero_iff s1.val (p ^ (2 * k))).mp hcast
    rcases hdvd_s1 with ⟨c, hc⟩
    have hs1_eq : s1 = ((p ^ (2 * k) * c : ℕ) : ZMod (p ^ (3 * k))) := by
      rw [← hc, ZMod.natCast_zmod_val]
    have hMs1 : (M : ZMod (p ^ (3 * k))) * s1 = 0 := by
      rw [hs1_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have heq : M * (p ^ (2 * k) * c) = p ^ (3 * k) * (n * c) := by
        simp only [M]
        have hpow : p ^ k * p ^ (2 * k) = p ^ (3 * k) := by rw [← pow_add]; congr 1; omega
        calc n * p ^ k * (p ^ (2 * k) * c) = (p ^ k * p ^ (2 * k)) * (n * c) := by ring
          _ = p ^ (3 * k) * (n * c) := by rw [hpow]
      rw [heq]; exact dvd_mul_right _ _
    simp only [α, mul_assoc, hMs1, mul_zero]
  have hα2_s2 : α ^ 2 * ∑ i ∈ S, ((i : ZMod (p ^ (3 * k)))⁻¹) ^ 2 = 0 := by
    have hdvd : p ^ k ∣ p ^ (3 * k) := pow_dvd_pow p (by omega)
    let π1 : ZMod (p ^ (3 * k)) →+* ZMod (p ^ k) := ZMod.castHom hdvd (ZMod (p ^ k))
    set s2 := ∑ i ∈ S, ((i : ZMod (p ^ (3 * k)))⁻¹) ^ 2
    have hπ1 : π1 s2 = 0 := by
      rw [map_sum]
      have hterm : ∀ i ∈ S, π1 (((i : ZMod (p ^ (3 * k)))⁻¹) ^ 2) = ((i : ZMod (p ^ k))⁻¹) ^ 2 := by
        intro i hi
        simp only [S, Finset.mem_filter] at hi
        have hcop3 := ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (3 * k)
        have hcop1 := ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right k
        have hu3 := (ZMod.isUnit_iff_coprime i (p ^ (3 * k))).mpr hcop3
        have hu1 := (ZMod.isUnit_iff_coprime i (p ^ k)).mpr hcop1
        have h1 : (i : ZMod (p ^ k)) * π1 ((i : ZMod (p ^ (3 * k)))⁻¹) = 1 := by
          have := congr_arg π1 (ZMod.mul_inv_of_unit _ hu3)
          simpa [map_mul, map_natCast] using this
        have hinv : π1 ((i : ZMod (p ^ (3 * k)))⁻¹) = (i : ZMod (p ^ k))⁻¹ :=
          hu1.mul_left_cancel (h1.trans (ZMod.mul_inv_of_unit _ hu1).symm)
        rw [map_pow, hinv]
      rw [Finset.sum_congr rfl hterm]
      exact BalaC9AE.sum_inv_sq_zmod p n k hp hp5 hk
    have hdvd_s2 : p ^ k ∣ s2.val := by
      have hcast : ((s2.val : ℕ) : ZMod (p ^ k)) = 0 := by
        have h := congr_arg π1 (ZMod.natCast_zmod_val s2)
        rw [map_natCast, hπ1] at h
        exact h
      exact (ZMod.natCast_eq_zero_iff s2.val (p ^ k)).mp hcast
    rcases hdvd_s2 with ⟨c, hc⟩
    have hs2_eq : s2 = ((p ^ k * c : ℕ) : ZMod (p ^ (3 * k))) := by
      rw [← hc, ZMod.natCast_zmod_val]
    have hM2s2 : ((M : ZMod (p ^ (3 * k)))) ^ 2 * s2 = 0 := by
      rw [hs2_eq, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have heq : M ^ 2 * (p ^ k * c) = p ^ (3 * k) * (n ^ 2 * c) := by
        simp only [M]
        have hpow : (p ^ k) ^ 2 * p ^ k = p ^ (3 * k) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (n * p ^ k) ^ 2 * (p ^ k * c) = ((p ^ k) ^ 2 * p ^ k) * (n ^ 2 * c) := by ring
          _ = p ^ (3 * k) * (n ^ 2 * c) := by rw [hpow]
      rw [heq]; exact dvd_mul_right _ _
    simp only [α, mul_pow, mul_assoc, hM2s2, mul_zero]
  have hα2_s1sq : α ^ 2 * (∑ i ∈ S, (i : ZMod (p ^ (3 * k)))⁻¹) ^ 2 = 0 := by
    have : α ^ 2 * (∑ i ∈ S, (i : ZMod (p ^ (3 * k)))⁻¹) ^ 2 =
        (α * ∑ i ∈ S, (i : ZMod (p ^ (3 * k)))⁻¹) ^ 2 := by ring
    rw [this, hα_s1, zero_pow (by norm_num)]
  have h2eq : (2 : ZMod (p ^ (3 * k))) * (∏ i ∈ S, (1 + α * (i : ZMod (p ^ (3 * k)))⁻¹)) = 2 := by
    rw [hexp, mul_assoc 2 α, hα_s1, mul_zero, add_zero, mul_sub, hα2_s1sq, hα2_s2, sub_self, add_zero]
  have hcop2 : Nat.Coprime 2 (p ^ (3 * k)) :=
    ((hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right (3 * k)
  have hu2 : IsUnit (2 : ZMod (p ^ (3 * k))) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop2
  exact hu2.mul_left_cancel (by simpa using h2eq)

-- 4. Factorial and AP product splits
private lemma BalaC9AE.prod_Icc_eq_factorial (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, i = N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma BalaC9AE.factorial_split (p m : ℕ) (hp : p.Prime) :
    (p * m).factorial = p ^ m * m.factorial *
      ∏ i ∈ (Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i), i := by
  rw [← BalaC9AE.prod_Icc_eq_factorial (p * m),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m)) (fun i => p ∣ i)]
  congr 1
  have hbij : ∏ i ∈ (Finset.Icc 1 (p * m)).filter (fun i => p ∣ i), i =
      ∏ j ∈ Finset.Icc 1 m, (p * j) := by
    apply Finset.prod_bij (fun i _ => i / p)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      rcases hi.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos]
      exact ⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter] at hi1 hi2
      rcases hi1.2 with ⟨j1, rfl⟩
      rcases hi2.2 with ⟨j2, rfl⟩
      rw [Nat.mul_div_cancel_left j1 hp.pos, Nat.mul_div_cancel_left j2 hp.pos] at heq
      rw [heq]
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp.pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith [hp.two_le], by nlinarith⟩, dvd_mul_right p j⟩
    · intro i hi
      simp only [Finset.mem_filter] at hi
      rcases hi.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos]
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, BalaC9AE.prod_Icc_eq_factorial]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]

private lemma BalaC9AE.ap_split (p m L : ℕ) (hp : p.Prime) :
    ∏ j ∈ Finset.Icc 1 (p * L), ((p * m) + 2 * j) =
      p ^ L * (∏ i ∈ Finset.Icc 1 L, (m + 2 * i)) *
        ∏ j ∈ (Finset.Icc 1 (p * L)).filter (fun j => ¬ p ∣ j), ((p * m) + 2 * j) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * L)) (fun j => p ∣ j)]
  congr 1
  have hbij : ∏ j ∈ (Finset.Icc 1 (p * L)).filter (fun j => p ∣ j), ((p * m) + 2 * j) =
      ∏ i ∈ Finset.Icc 1 L, (p * (m + 2 * i)) := by
    apply Finset.prod_bij (fun j _ => j / p)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      rcases hj.2 with ⟨i, rfl⟩
      rw [Nat.mul_div_cancel_left i hp.pos]
      exact ⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter] at hj1 hj2
      rcases hj1.2 with ⟨i1, rfl⟩
      rcases hj2.2 with ⟨i2, rfl⟩
      rw [Nat.mul_div_cancel_left i1 hp.pos, Nat.mul_div_cancel_left i2 hp.pos] at heq
      rw [heq]
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨p * i, ?_, Nat.mul_div_cancel_left i hp.pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith [hp.two_le], by nlinarith⟩, dvd_mul_right p i⟩
    · intro j hj
      simp only [Finset.mem_filter] at hj
      rcases hj.2 with ⟨i, rfl⟩
      rw [Nat.mul_div_cancel_left i hp.pos]; ring
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hsub : L + 1 - 1 = L := by omega
  rw [hsub]

private lemma BalaC9AE.prod_blocks_zmod (p n k c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ((∏ i ∈ (Finset.Icc 1 (c * (n * p ^ k))).filter (fun i => ¬ p ∣ i), i : ℕ) : ZMod (p ^ (3 * k))) =
      ((∏ i ∈ (Finset.Icc 1 (n * p ^ k)).filter (fun i => ¬ p ∣ i), i : ℕ) : ZMod (p ^ (3 * k))) ^ c := by
  set M := n * p ^ k
  induction c with
  | zero => simp
  | succ c ih =>
    have hdisj : Disjoint
        ((Finset.Icc 1 (c * M)).filter (fun i => ¬ p ∣ i))
        ((Finset.Icc (c * M + 1) ((c + 1) * M)).filter (fun i => ¬ p ∣ i)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : (Finset.Icc 1 ((c + 1) * M)).filter (fun i => ¬ p ∣ i) =
        ((Finset.Icc 1 (c * M)).filter (fun i => ¬ p ∣ i)) ∪
        ((Finset.Icc (c * M + 1) ((c + 1) * M)).filter (fun i => ¬ p ∣ i)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnd⟩
        by_cases hle : x ≤ c * M
        · exact Or.inl ⟨⟨h1, hle⟩, hnd⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hnd⟩
      · rintro (⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩)
        · exact ⟨⟨h1, by nlinarith⟩, hnd⟩
        · exact ⟨⟨by omega, h2⟩, hnd⟩
    rw [hunion, Finset.prod_union hdisj, Nat.cast_mul, ih, pow_succ]
    congr 1
    have hbij : ∏ i ∈ (Finset.Icc (c * M + 1) ((c + 1) * M)).filter (fun i => ¬ p ∣ i), (i : ZMod (p ^ (3 * k))) =
        ∏ j ∈ (Finset.Icc 1 M).filter (fun j => ¬ p ∣ j),
          ((j : ZMod (p ^ (3 * k))) + (c : ZMod (p ^ (3 * k))) * (M : ZMod (p ^ (3 * k)))) := by
      apply Finset.prod_bij (fun i _ => i - c * M)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        have hstep : (c + 1) * M = c * M + M := by ring
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro hdvd
        apply hi.2
        have hpcM : p ∣ c * M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n) c
        have heq : i = c * M + (i - c * M) := by omega
        rw [heq]; exact dvd_add hpcM hdvd
      · intro i1 hi1 i2 hi2 heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        have hstep : (c + 1) * M = c * M + M := by ring
        refine ⟨c * M + j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro hdvd
        apply hj.2
        have hpcM : p ∣ c * M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') n) c
        exact (Nat.dvd_add_right hpcM).mp hdvd
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi
        have heq : i = (i - c * M) + c * M := by omega
        conv_lhs => rw [heq]
        push_cast; rfl
    rw [Nat.cast_prod, hbij, BalaC9AE.prod_shift_zmod p n k hp hp5 hk (c : ZMod (p ^ (3 * k))), Nat.cast_prod]

private lemma BalaC9AE.card_coprime_Icc (p m : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i)).card = (p - 1) * m := by
  have hdisj : Disjoint
      ((Finset.Icc 1 (p * m)).filter (fun i => p ∣ i))
      ((Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  have hunion : ((Finset.Icc 1 (p * m)).filter (fun i => p ∣ i)) ∪
      ((Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i)) = Finset.Icc 1 (p * m) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have htot : ((Finset.Icc 1 (p * m)).filter (fun i => p ∣ i)).card +
      ((Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i)).card = (Finset.Icc 1 (p * m)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_tot : (Finset.Icc 1 (p * m)).card = p * m := by rw [Nat.card_Icc]; omega
  have hcard_dvd : ((Finset.Icc 1 (p * m)).filter (fun i => p ∣ i)).card = m := by
    have hbij : ((Finset.Icc 1 (p * m)).filter (fun i => p ∣ i)).card = (Finset.Icc 1 m).card := by
      apply Finset.card_bij (fun i _ => i / p)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        rcases hi.2 with ⟨j, rfl⟩
        rw [Nat.mul_div_cancel_left j hp.pos]
        exact ⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩
      · intro i1 hi1 i2 hi2 heq
        simp only [Finset.mem_filter] at hi1 hi2
        rcases hi1.2 with ⟨j1, rfl⟩
        rcases hi2.2 with ⟨j2, rfl⟩
        rw [Nat.mul_div_cancel_left j1 hp.pos, Nat.mul_div_cancel_left j2 hp.pos] at heq
        rw [heq]
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp.pos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by nlinarith [hp.two_le], by nlinarith⟩, dvd_mul_right p j⟩
    rw [hbij, Nat.card_Icc]; omega
  rw [hcard_tot, hcard_dvd] at htot
  have hmul : (p - 1) * m + m = p * m := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith [hp.one_lt])]
  omega

-- 5. Main theorem
theorem wishpool_solution : wishpool_target_prop := by
  intro p n k hp hp5 hn hk
  set m := n * p ^ (k - 1)
  set M := n * p ^ k with hMdef
  have hM : M = p * m := by
    simp only [M, m]
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow]; ring
  have hden_pos : ∀ r : ℕ, 0 < (3 * r).factorial * (2 * r).factorial *
      ∏ j ∈ Finset.Icc 1 (4 * r), (r + 2 * j) := by
    intro r
    have hp_pos : 0 < ∏ j ∈ Finset.Icc 1 (4 * r), (r + 2 * j) :=
      Finset.prod_pos (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
    positivity
  set numM := (9 * M).factorial * 2 ^ (4 * M)
  set denM := (3 * M).factorial * (2 * M).factorial * ∏ j ∈ Finset.Icc 1 (4 * M), (M + 2 * j)
  set numm := (9 * m).factorial * 2 ^ (4 * m)
  set denm := (3 * m).factorial * (2 * m).factorial * ∏ j ∈ Finset.Icc 1 (4 * m), (m + 2 * j)
  set xN := numM / denM
  set yN := numm / denm
  have hx_mul : xN * denM = numM := Nat.div_mul_cancel (BalaC9AE.int_dvd M)
  have hy_mul : yN * denm = numm := Nat.div_mul_cancel (BalaC9AE.int_dvd m)
  refine ⟨(xN : ℤ), (yN : ℤ), ?_, ?_, ?_⟩
  · simp only [a347858]
    rw [BalaC9AE.gamma_ratio M]
    have hden_ne : (denM : ℝ) ≠ 0 := by exact_mod_cast (hden_pos M).ne'
    have hx_real : (xN : ℝ) * (denM : ℝ) = (numM : ℝ) := by exact_mod_cast hx_mul
    have heq : (xN : ℝ) = (numM : ℝ) / (denM : ℝ) := eq_div_of_mul_eq hden_ne hx_real
    rw [Int.cast_natCast, heq]
    simp only [numM, denM]
    push_cast
    ring
  · simp only [a347858]
    rw [BalaC9AE.gamma_ratio m]
    have hden_ne : (denm : ℝ) ≠ 0 := by exact_mod_cast (hden_pos m).ne'
    have hy_real : (yN : ℝ) * (denm : ℝ) = (numm : ℝ) := by exact_mod_cast hy_mul
    have heq : (yN : ℝ) = (numm : ℝ) / (denm : ℝ) := eq_div_of_mul_eq hden_ne hy_real
    rw [Int.cast_natCast, heq]
    simp only [numm, denm]
    push_cast
    ring
  · rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast]
    have hcop2 : Nat.Coprime 2 (p ^ (3 * k)) :=
      ((hp.coprime_iff_not_dvd).mpr (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right (3 * k)
    have hcop4 : Nat.Coprime 4 (p ^ (3 * k)) :=
      ((hp.coprime_iff_not_dvd).mpr (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)).symm.pow_right (3 * k)
    have hu2 : IsUnit (2 : ZMod (p ^ (3 * k))) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop2
    have hu4 : IsUnit (4 : ZMod (p ^ (3 * k))) := (ZMod.isUnit_iff_coprime 4 _).mpr hcop4
    have h2inv : (2 : ZMod (p ^ (3 * k))) * (2 : ZMod (p ^ (3 * k)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu2
    have h4inv : (4 : ZMod (p ^ (3 * k))) * (4 : ZMod (p ^ (3 * k)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu4
    set S := (Finset.Icc 1 M).filter (fun i => ¬ p ∣ i)
    set S4 := (Finset.Icc 1 (4 * M)).filter (fun i => ¬ p ∣ i)
    set P1 := ∏ i ∈ S, i
    set P2 := ∏ i ∈ (Finset.Icc 1 (2 * M)).filter (fun i => ¬ p ∣ i), i
    set P3 := ∏ i ∈ (Finset.Icc 1 (3 * M)).filter (fun i => ¬ p ∣ i), i
    set P4 := ∏ i ∈ S4, i
    set P9 := ∏ i ∈ (Finset.Icc 1 (9 * M)).filter (fun i => ¬ p ∣ i), i
    set Q4 := ∏ j ∈ S4, (M + 2 * j)
    have hfac9 : (9 * M).factorial = p ^ (9 * m) * (9 * m).factorial * P9 := by
      have h := BalaC9AE.factorial_split p (9 * m) hp
      have heq : p * (9 * m) = 9 * M := by rw [hM]; ring
      rwa [heq] at h
    have hfac3 : (3 * M).factorial = p ^ (3 * m) * (3 * m).factorial * P3 := by
      have h := BalaC9AE.factorial_split p (3 * m) hp
      have heq : p * (3 * m) = 3 * M := by rw [hM]; ring
      rwa [heq] at h
    have hfac2 : (2 * M).factorial = p ^ (2 * m) * (2 * m).factorial * P2 := by
      have h := BalaC9AE.factorial_split p (2 * m) hp
      have heq : p * (2 * m) = 2 * M := by rw [hM]; ring
      rwa [heq] at h
    have hap : ∏ j ∈ Finset.Icc 1 (4 * M), (M + 2 * j) =
        p ^ (4 * m) * (∏ i ∈ Finset.Icc 1 (4 * m), (m + 2 * i)) * Q4 := by
      have h := BalaC9AE.ap_split p m (4 * m) hp
      have heq : p * (4 * m) = 4 * M := by rw [hM]; ring
      rw [heq, ← hM] at h
      exact h
    have hnat_eq : xN * (P3 * P2 * Q4) = yN * (P9 * 2 ^ ((p - 1) * (4 * m))) := by
      have hcancel : p ^ (9 * m) * denm ≠ 0 := by
        have := hden_pos m; positivity
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hcancel)
      have hpow_p : p ^ (3 * m) * p ^ (2 * m) * p ^ (4 * m) = p ^ (9 * m) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow_2 : 2 ^ (4 * m) * 2 ^ ((p - 1) * (4 * m)) = 2 ^ (4 * M) := by
        rw [← pow_add, hM]
        congr 1
        have : 4 * m + (p - 1) * (4 * m) = p * (4 * m) := by
          rw [Nat.sub_mul, one_mul, add_comm, Nat.sub_add_cancel (by nlinarith [hp.one_lt])]
        rw [this]; ring
      have hLHS : p ^ (9 * m) * denm * (xN * (P3 * P2 * Q4)) = numM := by
        calc p ^ (9 * m) * denm * (xN * (P3 * P2 * Q4))
            = xN * (p ^ (9 * m) * denm * (P3 * P2 * Q4)) := by ring
          _ = xN * denM := by
              congr 1
              simp only [denM, denm]
              rw [hfac3, hfac2, hap, ← hpow_p]
              ring
          _ = numM := hx_mul
      have hRHS : p ^ (9 * m) * denm * (yN * (P9 * 2 ^ ((p - 1) * (4 * m)))) = numM := by
        calc p ^ (9 * m) * denm * (yN * (P9 * 2 ^ ((p - 1) * (4 * m))))
            = p ^ (9 * m) * (yN * denm) * (P9 * 2 ^ ((p - 1) * (4 * m))) := by ring
          _ = p ^ (9 * m) * numm * (P9 * 2 ^ ((p - 1) * (4 * m))) := by rw [hy_mul]
          _ = numM := by
              simp only [numM, numm]
              rw [hfac9, ← hpow_2]
              ring
      exact hLHS.trans hRHS.symm
    have hz_eq := congr_arg (fun a : ℕ => (a : ZMod (p ^ (3 * k)))) hnat_eq
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz_eq
    have hP9 : (P9 : ZMod (p ^ (3 * k))) = (P1 : ZMod (p ^ (3 * k))) ^ 9 :=
      BalaC9AE.prod_blocks_zmod p n k 9 hp hp5 hk
    have hP4 : (P4 : ZMod (p ^ (3 * k))) = (P1 : ZMod (p ^ (3 * k))) ^ 4 :=
      BalaC9AE.prod_blocks_zmod p n k 4 hp hp5 hk
    have hP3 : (P3 : ZMod (p ^ (3 * k))) = (P1 : ZMod (p ^ (3 * k))) ^ 3 :=
      BalaC9AE.prod_blocks_zmod p n k 3 hp hp5 hk
    have hP2 : (P2 : ZMod (p ^ (3 * k))) = (P1 : ZMod (p ^ (3 * k))) ^ 2 :=
      BalaC9AE.prod_blocks_zmod p n k 2 hp hp5 hk
    have hshift : ∏ j ∈ S4, ((j : ZMod (p ^ (3 * k))) +
        (2 : ZMod (p ^ (3 * k)))⁻¹ * (M : ZMod (p ^ (3 * k)))) =
        ∏ j ∈ S4, (j : ZMod (p ^ (3 * k))) := by
      have h := BalaC9AE.prod_shift_zmod p (4 * n) k hp hp5 hk
        ((2 : ZMod (p ^ (3 * k)))⁻¹ * (4 : ZMod (p ^ (3 * k)))⁻¹)
      have h4nM : 4 * n * p ^ k = 4 * M := by rw [hMdef]; ring
      simp only [h4nM] at h
      have hterm : ((2 : ZMod (p ^ (3 * k)))⁻¹ * (4 : ZMod (p ^ (3 * k)))⁻¹) *
          ((4 * M : ℕ) : ZMod (p ^ (3 * k))) =
          (2 : ZMod (p ^ (3 * k)))⁻¹ * (M : ZMod (p ^ (3 * k))) := by
        push_cast
        linear_combination ((2 : ZMod (p ^ (3 * k)))⁻¹ * (M : ZMod (p ^ (3 * k)))) * h4inv
      rw [hterm] at h
      exact h
    have hQ4 : (Q4 : ZMod (p ^ (3 * k))) =
        (2 : ZMod (p ^ (3 * k))) ^ ((p - 1) * (4 * m)) * (P4 : ZMod (p ^ (3 * k))) := by
      have hQ4_rw : (Q4 : ZMod (p ^ (3 * k))) =
          (2 : ZMod (p ^ (3 * k))) ^ S4.card *
            ∏ j ∈ S4, ((j : ZMod (p ^ (3 * k))) +
              (2 : ZMod (p ^ (3 * k)))⁻¹ * (M : ZMod (p ^ (3 * k)))) := by
        simp only [Q4, Nat.cast_prod]
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        push_cast
        linear_combination (-(M : ZMod (p ^ (3 * k)))) * h2inv
      have hcard : S4.card = (p - 1) * (4 * m) := by
        have h := BalaC9AE.card_coprime_Icc p (4 * m) hp
        have heq : p * (4 * m) = 4 * M := by rw [hM]; ring
        rwa [heq] at h
      rw [hQ4_rw, hcard, hshift, ← Nat.cast_prod]
    rw [hP9, hP3, hP2, hQ4, hP4] at hz_eq
    have hu_P1 : IsUnit (P1 : ZMod (p ^ (3 * k))) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.prod_left
      intro i hi
      simp only [S, Finset.mem_filter] at hi
      exact ((hp.coprime_iff_not_dvd).mpr hi.2).symm.pow_right (3 * k)
    have hu_all : IsUnit ((P1 : ZMod (p ^ (3 * k))) ^ 9 *
        (2 : ZMod (p ^ (3 * k))) ^ ((p - 1) * (4 * m))) :=
      (hu_P1.pow 9).mul (hu2.pow _)
    have hz_eq2 : (xN : ZMod (p ^ (3 * k))) * ((P1 : ZMod (p ^ (3 * k))) ^ 9 *
        (2 : ZMod (p ^ (3 * k))) ^ ((p - 1) * (4 * m))) =
        (yN : ZMod (p ^ (3 * k))) * ((P1 : ZMod (p ^ (3 * k))) ^ 9 *
          (2 : ZMod (p ^ (3 * k))) ^ ((p - 1) * (4 * m))) := by
      linear_combination hz_eq
    exact hu_all.mul_right_cancel hz_eq2
