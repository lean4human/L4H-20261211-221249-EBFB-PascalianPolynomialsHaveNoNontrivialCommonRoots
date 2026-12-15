import Target

open Finset

-- Levens, Conjecture 4.4. The transformed variable w = z + 1/z
-- separates the lower bound for a common root from the upper bounds below.

noncomputable def lvHorner (a : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => a 0
  | n+1 => z * lvHorner a z n + a (n+1)

lemma lvLower (a : ℕ → ℝ) (z : ℂ) (R : ℝ) (n : ℕ)
    (ha : 0 < a 0) (hz : ‖z‖ < R)
    (hg : ∀ i < n, R * a i ≤ a (i+1)) :
    ‖(R-z)*lvHorner a z n - ↑(R*a n)‖ < R*a n := by
  have hr := lt_of_le_of_lt (norm_nonneg z) hz
  induction n with
  | zero =>
    rw [lvHorner, Complex.ofReal_mul, show ((R:ℂ)-z)*a 0 - R*a 0 = -z*a 0 by ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_lt_mul_of_pos_right hz ha
  | succ n ih =>
    specialize ih (fun i hi => hg i (by omega))
    have h := hg n (by omega)
    have hp := lt_of_le_of_lt (norm_nonneg _) ih
    have ht : 0 < a (n+1) := hp.trans_le h
    rw [lvHorner]
    have he : ((R:ℂ)-z)*(z*lvHorner a z n + a (n+1)) - ↑(R*a (n+1)) =
        z * ((((R:ℂ)-z)*lvHorner a z n - ↑(R*a n)) - ↑(a (n+1)-R*a n)) := by
      push_cast
      ring
    rw [he, norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg z)) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)) (mul_lt_mul_of_pos_right hz ht)
    linarith

lemma lvNonzero (a : ℕ → ℝ) (z : ℂ) (R : ℝ) (n : ℕ)
    (ha : 0 < a 0) (hz : ‖z‖ < R)
    (hg : ∀ i < n, R * a i ≤ a (i+1)) :
    lvHorner a z n ≠ 0 := by
  intro e
  have h := lvLower a z R n ha hz hg
  rw [e, mul_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
  exact (not_lt_of_ge (le_abs_self _)) h

noncomputable def lvC (n : ℕ) : ℝ := n.choose (n/2)
noncomputable def lvR (r : ℕ) : ℝ := 2 - 1 / ((r:ℝ)+1)

lemma lvPos (n : ℕ) : 0 < lvC n := by
  unfold lvC
  exact_mod_cast Nat.choose_pos (show n/2 ≤ n by omega)

lemma lvEven (r : ℕ) : lvC (2*r+1) = lvR r * lvC (2*r) := by
  unfold lvC lvR
  rw [show (2*r+1)/2 = r by omega, show 2*r/2 = r by omega]
  have h := Nat.choose_mul_succ_eq (2*r) r
  rw [show 2*r+1-r = r+1 by omega] at h
  field_simp
  have h' : ((2*r).choose r : ℝ)*(2*(r:ℝ)+1) = ((2*r+1).choose r : ℝ)*(r+1:ℝ) := by
    exact_mod_cast h
  linarith

lemma lvOdd (r : ℕ) : lvC (2*r+2) = 2 * lvC (2*r+1) := by
  unfold lvC
  rw [show (2*r+2)/2 = r+1 by omega, show (2*r+1)/2 = r by omega,
    Nat.choose_succ_succ (2*r+1) r, Nat.choose_symm_half]
  push_cast
  ring

lemma lvGrowth (r i : ℕ) (h : 2*r ≤ i) : lvR r * lvC i ≤ lvC (i+1) := by
  have hi : (r:ℝ) ≤ ↑(i/2 : ℕ) := by exact_mod_cast (show r ≤ i/2 by omega)
  have hpos := lvPos i
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with he | he
  · rw [he, lvEven]
    apply mul_le_mul_of_nonneg_right _ (lvPos _).le
    unfold lvR
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  · rw [he, lvOdd]
    apply mul_le_mul_of_nonneg_right _ (lvPos _).le
    exact sub_le_self _ (by positivity)

noncomputable def lvH (z w : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => w * lvH z w n + (1-z) * lvC n

lemma lvTail (z w : ℂ) (m k : ℕ) (hm : lvH z w m = 0) :
    lvH z w (m+k+1) = (1-z)*lvHorner (fun i => lvC (m+i)) w k := by
  induction k with
  | zero => simp [lvH, lvHorner, hm]
  | succ k ih =>
    rw [lvH, show m+(k+1) = m+k+1 by omega, ih, lvHorner]
    ring

lemma lvCommon (z w : ℂ) (m n r : ℕ) (h : m < n) (h2 : 2*r ≤ m)
    (hz : z ≠ 1) (hm : lvH z w m = 0) (hn : lvH z w n = 0) : lvR r ≤ ‖w‖ := by
  by_contra! hlt
  rw [show n = m + (n-m-1) + 1 by omega, lvTail z w m _ hm] at hn
  exact lvNonzero (fun i => lvC (m+i)) w (lvR r) (n-m-1) (lvPos _) hlt
    (fun i _ => lvGrowth r (m+i) (by omega)) ((mul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr (Ne.symm hz)))

noncomputable def lvP (n : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range (n+1), (n.choose (i/2) : ℂ)*z^i

lemma lvReverse (n : ℕ) (z : ℂ) :
    (∑ j ∈ range (n+1), (n.choose ((n-j)/2) : ℂ)*z^(n-j)) = lvP n z := by
  simpa [lvP] using sum_range_reflect (fun i => (n.choose (i/2) : ℂ)*z^i) (n+1)

lemma lvStep (n : ℕ) (z : ℂ) :
    lvP (n+1) z = (1+z^2)*lvP n z + (1-z)*lvC n*z^(n+1) := by
  let f := fun i => (n.choose (i/2) : ℂ)*z^i
  let g := fun i => ((n+1).choose (i/2) : ℂ)*z^i
  have eq : ∑ i ∈ range (n+2), (g i - f i) = z^2 * ∑ i ∈ range n, f i := by
    rw [sum_range_succ', sum_range_succ', mul_sum]
    have ez : g 0 - f 0 = 0 := by simp [g,f]
    have eo : g 1 - f 1 = 0 := by simp [g,f]
    rw [ez, eo, add_zero, add_zero]
    apply sum_congr rfl
    intro i _
    dsimp [g,f]
    rw [show (i+1+1)/2=i/2+1 by omega, Nat.choose_succ_succ]
    push_cast
    ring
  rw [sum_sub_distrib, sum_range_succ f (n+1)] at eq
  have top : f (n+1) = lvC n*z^(n+1) := by
    simp only [f, lvC, Complex.ofReal_natCast]
    congr 2
    exact Nat.choose_symm_of_eq_add (by omega)
  change ∑ i ∈ range (n+2), g i = (1+z^2)*(∑ i ∈ range (n+1), f i) + _
  rw [top, sum_range_succ f n] at eq
  rw [sum_range_succ f n]
  have t : f n = lvC n*z^n := by simp [f,lvC]
  rw [t] at eq ⊢
  simp only [lvC, Complex.ofReal_natCast] at eq ⊢
  linear_combination eq

lemma lvTransfer (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    lvP n z = z^n * lvH z (z+z⁻¹) n := by
  induction n with
  | zero => simp [lvP,lvH]
  | succ n ih =>
    rw [lvStep, ih, lvH, pow_succ]
    field_simp
    ring

-- Multiply the normalized polynomials at reciprocal arguments.
noncomputable def lvF (z y w : ℂ) (n : ℕ) := lvH z w n * lvH y w n

noncomputable def lvJ (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => w * lvJ w n + 2 * lvC n

lemma lvCross (z y w : ℂ) (hs : z+y=w) (hp : z*y=1) (n : ℕ) :
    (1-y)*lvH z w n + (1-z)*lvH y w n = (2-w)*lvJ w n := by
  have h : (1-z)*(1-y) = 2-w := by linear_combination hp - hs
  induction n with
  | zero =>
    simp only [lvH, lvJ]
    linear_combination -hs
  | succ n ih =>
    rw [lvH, lvH, lvJ]
    linear_combination w*ih + 2*(lvC n : ℂ)*h

lemma lvProdStep (z y w : ℂ) (hs : z+y=w) (hp : z*y=1) (n : ℕ) :
    lvF z y w (n+1) = w^2 * lvF z y w n +
      (lvC n : ℂ) * w * (2-w)*lvJ w n + (lvC n : ℂ)^2*(2-w) := by
  have h : (1-z)*(1-y) = 2-w := by linear_combination hp - hs
  unfold lvF
  rw [lvH, lvH]
  linear_combination (lvC n : ℂ)*w*lvCross z y w hs hp n + (lvC n : ℂ)^2*h

noncomputable def lvB (r : ℕ) : ℂ := lvC (2*r)

lemma lvCB (r : ℕ) : (lvC (2*r+1) : ℂ) = lvB (r+1)/2 := by
  unfold lvB
  rw [show 2*(r+1) = 2*r+2 by omega, lvOdd]
  push_cast
  ring

noncomputable def lvU (w : ℂ) : ℕ → ℂ
  | 0 => lvB 0
  | r+1 => w^2 * lvU w r + lvB (r+1)

lemma lvBzero : lvB 0 = 1 := by simp [lvB, lvC]

lemma lvJodd (w : ℂ) (r : ℕ) : lvJ w (2*r+1) = (w+2)*lvU w r := by
  induction r with
  | zero =>
    simp [lvJ, lvU, lvB, lvC]
  | succ r ih =>
    rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega, lvJ, lvJ, ih, lvCB,
      show 2*r+1+1 = 2*(r+1) by omega, lvU]
    change w*(w*((w+2)*lvU w r)+2*(lvB (r+1)/2))+2*lvB (r+1) = _
    ring

lemma lvJeven (w : ℂ) (r : ℕ) :
    lvJ w (2*(r+1)) = w*(w+2)*lvU w r + lvB (r+1) := by
  rw [show 2*(r+1) = 2*r+1+1 by omega, lvJ, lvJodd, lvCB]
  ring

lemma lvBstep (r : ℕ) : ((r:ℂ)+1)*lvB (r+1) = (4*r+2)*lvB r := by
  have h := lvCB r
  rw [lvEven, lvR] at h
  push_cast at h
  change (2 - 1 / ((r:ℂ)+1))*lvB r = lvB (r+1)/2 at h
  have h0 : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  field_simp at h
  linear_combination -h

noncomputable def lvT (w : ℂ) (a : ℕ) : ℕ → ℂ
  | 0 => lvB 0 / (a:ℂ)
  | k+1 => w^2 * lvT w a k + lvB (k+1)/((a:ℂ)+k+1)

lemma lvDen (a k : ℕ) : (a:ℂ)+k+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a+k)

lemma lvCoeff (w : ℂ) (a k : ℕ) (ha : 0 < a) :
    a*w^2*lvT w a k + (4-w^2)*lvU w k - 2*(2*a+1)*lvT w (a+1) k =
    ((k:ℂ)+1)*lvB (k+1)/((a:ℂ)+k+1) := by
  induction k with
  | zero =>
    rw [lvBstep, lvT, lvT, lvU, lvBzero]
    push_cast
    have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hn' : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    field_simp
    ring
  | succ k ih =>
    rw [lvBstep, lvT, lvT, lvU]
    push_cast
    rw [show (a:ℂ)+1+k+1 = a+(k+1:ℂ)+1 by ring]
    have d := lvDen a k
    have d' := lvDen a (k+1)
    push_cast at d'
    linear_combination (norm := (field_simp; ring)) w^2*ih

noncomputable def lvK (w : ℂ) (r : ℕ) := (2*(r:ℂ)+3)*lvT w (r+2) r
noncomputable def lvA (w : ℂ) (r : ℕ) := ((r:ℂ)+1)*w^2*lvT w (r+1) r + lvB (r+1)/2

lemma lvKA (w : ℂ) (r : ℕ) :
    lvA w r + (4-w^2)*lvU w r - lvB (r+1) = 2*lvK w r := by
  have h := lvCoeff w (r+1) r (by omega)
  push_cast at h
  have he : ((r:ℂ)+1)*lvB (r+1)/(r+1+r+1:ℂ) = lvB (r+1)/2 := by
    have hn := lvDen (r+1) r
    push_cast at hn
    field_simp
    ring
  rw [he] at h
  unfold lvK lvA
  linear_combination h

lemma lvKT (w : ℂ) (r : ℕ) :
    (2*(r:ℂ)+3)*lvT w (r+2) (r+1) = w^2*lvK w r + lvB (r+1) := by
  rw [lvT, lvK]
  push_cast
  have hn := lvDen (r+2) r
  push_cast at hn
  field_simp
  ring

lemma lvForms (z y w : ℂ) (hs : z+y=w) (hp : z*y=1) (r : ℕ) :
    lvF z y w (2*r+1) = (w+2)*(2*(r:ℂ)+1)*lvB r*lvT w (r+1) r ∧
    lvF z y w (2*(r+1)) = lvB (r+1)*(lvA w r + w*lvK w r) := by
  induction r with
  | zero =>
    have ho : lvF z y w 1 = w+2 := by
      rw [lvProdStep z y w hs hp 0]
      simp only [lvF, lvH, lvJ, lvC]
      norm_num
      ring
    constructor
    · simpa [lvBzero, lvT] using ho
    · change lvF z y w (1+1) = _
      rw [lvProdStep z y w hs hp 1, ho]
      have hb : lvB 1 = 2 := by norm_num [lvB, lvC, Nat.choose]
      norm_num [lvA, lvK, lvT, lvBzero, hb, lvJ, lvC]
      ring
  | succ r ih =>
    have ho : lvF z y w (2*(r+1)+1) = (w+2)*(2*((r+1:ℕ):ℂ)+1)*lvB (r+1)*lvT w (r+2) (r+1) := by
      rw [lvProdStep z y w hs hp, ih.2, lvJeven]
      change w^2*_ + lvB (r+1)*w*(2-w)*_ + lvB (r+1)^2*(2-w) = _
      push_cast
      linear_combination lvB (r+1)*w^2*lvKA w r - (w+2)*lvB (r+1)*lvKT w r
    refine ⟨ho, ?_⟩
    rw [show 2*(r+1+1) = 2*(r+1)+1+1 by omega, lvProdStep z y w hs hp, ho, lvCB, lvJodd]
    have hb := lvBstep (r+1)
    have h := lvKA w (r+1)
    unfold lvA at *
    linear_combination lvB (r+2)*w/2*h - w^2*(w+2)/2*lvT w (r+2) (r+1)*hb

noncomputable def lvD (r j : ℕ) := lvC (2*j) / ((r:ℝ)+1+j)
noncomputable def lvQ (r : ℕ) := 4 - 8 / (2*(r:ℝ)+1)

lemma lvDpos (r j : ℕ) : 0 < lvD r j :=
  div_pos (lvPos _) (by positivity)

lemma lvDstep (r j : ℕ) (hj : j < r) :
    lvD r (j+1) ≤ lvQ r * lvD r j := by
  have hc : ((j:ℝ)+1)*lvC (2*(j+1)) = (4*j+2)*lvC (2*j) := by
    have h := lvBstep j
    unfold lvB at h
    exact_mod_cast h
  have h1 : (j:ℝ) + 1 ≤ r := by exact_mod_cast hj
  have h2 : 1 ≤ (r:ℝ) := by linarith
  have hp := lvPos (2*j)
  have h3 : (4*(j:ℝ)+2)/(j+1) ≤ (4*r-2)/(r:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have h4 : ((r:ℝ)+1+j)/(r+1+j+1) ≤ 2*r/(2*(r:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : lvD r (j+1) =
      ((4*(j:ℝ)+2)/(j+1) * (((r:ℝ)+1+j)/(r+1+j+1))) * lvD r j := by
    unfold lvD
    push_cast
    rw [show (r:ℝ)+1+(j+1) = r+1+j+1 by ring]
    field_simp
    linear_combination hc
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (lvDpos r j).le
  refine (mul_le_mul h3 h4 (by positivity) (by exact le_trans (by positivity) h3)).trans ?_
  unfold lvQ
  have hr : 0 < (r:ℝ) := by linarith
  field_simp
  linarith

lemma lvQsmall (r : ℕ) (hr : 0 < r) : lvQ r < lvR r ^ 2 := by
  unfold lvQ lvR
  field_simp
  nlinarith

lemma lvTfar (r k : ℕ) (hk : k ≤ r) (w : ℂ) (hw : lvQ r < ‖w^2‖) :
    lvQ r * lvD r k <
      ‖(w^2-(lvQ r : ℂ))*lvT w (r+1) k + ↑(lvQ r * lvD r k)‖ := by
  induction k with
  | zero =>
    have he : lvT w (r+1) 0 = (lvD r 0 : ℂ) := by simp [lvT, lvD, lvB]
    rw [he, Complex.ofReal_mul, sub_mul, sub_add_cancel, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (lvDpos _ _)]
    exact mul_lt_mul_of_pos_right hw (lvDpos _ _)
  | succ k ih =>
    specialize ih (by omega)
    have hd := lvDstep r k hk
    have he : lvT w (r+1) (k+1) = w^2*lvT w (r+1) k + (lvD r (k+1) : ℂ) := by
      simp only [lvT, lvD, lvB]
      push_cast
      ring
    let Z := (w^2-(lvQ r : ℂ))*lvT w (r+1) k + ↑(lvQ r * lvD r k)
    let b := lvQ r * lvD r k - lvD r (k+1)
    have hb : 0 ≤ b := sub_nonneg.mpr hd
    have hZ : lvD r (k+1) < ‖Z - (b:ℂ)‖ := by
      have hh := norm_sub_norm_le Z (b:ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb] at hh
      change lvQ r * lvD r k < ‖Z‖ at ih
      unfold b at hh
      linarith
    rw [he, show (w^2-(lvQ r : ℂ))*(w^2*lvT w (r+1) k + (lvD r (k+1) : ℂ)) +
        ↑(lvQ r * lvD r (k+1)) = w^2*(Z-(b:ℂ)) by
      unfold Z b
      push_cast
      ring, norm_mul]
    exact (mul_lt_mul_of_pos_right hw (lvDpos _ _)).trans_le
      (mul_le_mul_of_nonneg_left hZ.le (norm_nonneg _))

lemma lvRpos (r : ℕ) : 0 < lvR r := by
  unfold lvR
  have h : 1 / ((r:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  linarith

lemma lvBne (r : ℕ) : lvB r ≠ 0 := by
  unfold lvB
  exact_mod_cast (lvPos (2*r)).ne'

lemma lvOddDone (z y w : ℂ) (hs : z+y=w) (hp : z*y=1) (r : ℕ)
    (h : lvR r ≤ ‖w‖) (hm : lvH z w (2*r+1) = 0) : z = -1 := by
  have hf := (lvForms z y w hs hp r).1
  unfold lvF at hf
  rw [hm, zero_mul] at hf
  have ht : lvT w (r+1) r ≠ 0 := by
    by_cases hr : r = 0
    · subst r
      simp [lvT,lvBzero]
    have hw : lvQ r < ‖w^2‖ := by
      rw [norm_pow]
      exact (lvQsmall r (by omega)).trans_le (pow_le_pow_left₀ (lvRpos r).le h 2)
    have H := lvTfar r r le_rfl w hw
    have hq : 0 ≤ lvQ r := by
      have hh : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      unfold lvQ
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    intro he
    rw [he, mul_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hq (lvDpos r r).le)] at H
    exact lt_irrefl _ H
  have hc : 2*(r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*r)
  have hw := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right ht)).resolve_right
    (lvBne r))).resolve_right hc
  have he : (z+1)^2 = 0 := by linear_combination z*hs + z*hw - hp
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp he)

lemma lvSquareBound (k l : ℝ) (hk : 1 ≤ k) (hl : 0 ≤ l) (hl' : l = 0 ∨ 1 ≤ l) :
    (6*k*(l+1/4))^2 ≤ (k+l)^2*(3*k+1)*(3*l+1) := by
  have kp : 0 ≤ k := by linarith
  have aux : 0 ≤ 3*k*(k^2-3*k*l+3*l^2)+3*l^3+(k+l)^2-9*k^2/4 := by
    by_cases h : 2 ≤ k
    · have q : 0 ≤ 3*k*(k-2)^2 := by positivity
      have t : 0 ≤ k*(3*l-3*k/2)^2 := by positivity
      have u : 0 ≤ k^2*(k-2) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith [show 0 ≤ l^3 by positivity, mul_nonneg kp hl, sq_nonneg l, sq_nonneg k]
    · rcases hl' with he|he
      · subst l
        nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ k-1 by linarith)]
      · have hq : 0 ≤ k*(3*l-3*k/2)^2 := by positivity
        have hx : 0 ≤ (l-k/2)*(l+5*k/2) := mul_nonneg (by linarith) (by positivity)
        linarith [show 0 ≤ l^3 by positivity, show 0 ≤ k^3 by positivity]
  linarith [show 0 ≤ k*l*(k-l)^2 by positivity]

lemma lvRatioBound (r l : ℝ) (hr : 0 < r) (hl : 0 ≤ l) :
    let d := (1+1/(2*r))^2*((r+l)/(r+l+1))-1
    0 ≤ d ∧ d ≤ (l+1/4)/r^2 := by
  dsimp only
  constructor <;> field_simp <;> nlinarith [mul_nonneg hr.le hl]

open Real

lemma lvExp (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) :
    Real.exp x ≤ (1+9/25*x)*(1+x) := by
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1/2:ℝ))
    (sub_nonneg.mpr h') h (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  have he : Real.exp (1/2) ≤ 1.649 := by
    have h2 : Real.exp (1/2)^2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9]
  have hp : Real.exp (x/2) ≤ 1 + 0.649*x := by
    rw [show x/2 = x*(1/2) by ring]
    linarith [mul_le_mul_of_nonneg_left he h]
  rw [show Real.exp x = Real.exp (x/2)^2 by rw [sq, ← Real.exp_add]; ring_nf]
  nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le hp 2]

lemma lvScale (r j : ℕ) (hr : 0 < r) (hj : j ≤ r) (u : ℂ)
    (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) :
    (r:ℝ) / (r+j:ℝ) * ‖u‖^(2*j) ≤ 1+9/25*((j:ℝ)/r) := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h : ‖u‖ ≤ Real.exp (1/(2*(r:ℝ))) := by
    refine hu.trans ?_
    have ht := Real.add_one_le_exp (1/(2*(r:ℝ)))
    linarith [one_div_le_one_div_of_le (show 0 < 2*(r:ℝ) by positivity)
      (show 2*(r:ℝ) ≤ 2*r+1 by linarith)]
  have hh := pow_le_pow_left₀ (norm_nonneg u) h (2*j)
  rw [← Real.exp_nat_mul, show ((2*j:ℕ):ℝ)*(1/(2*(r:ℝ))) = j/(r:ℝ) by
    push_cast; field_simp] at hh
  have he := lvExp (j/(r:ℝ)) (by positivity) ((div_le_one rp).mpr hj')
  refine (mul_le_mul_of_nonneg_left (hh.trans he) (by positivity : 0 ≤ (r:ℝ)/(r+j))).trans ?_
  field_simp
  linarith

noncomputable def lvSmallB (j : ℕ) : ℝ := lvC (2*j) / 4^j

lemma lvSmallStep (j : ℕ) :
    (2*(j:ℝ)+2)*lvSmallB (j+1) = (2*j+1)*lvSmallB j := by
  have hc : ((j:ℝ)+1)*lvC (2*(j+1)) = (4*j+2)*lvC (2*j) := by
    have h := lvBstep j
    unfold lvB at h
    exact_mod_cast h
  unfold lvSmallB
  rw [pow_succ]
  field_simp
  linarith

lemma lvSmallBound (j : ℕ) : lvSmallB j ^ 2 * (3*(j:ℝ)+1) ≤ 1 := by
  induction j with
  | zero => norm_num [lvSmallB,lvC]
  | succ j ih =>
    push_cast
    have h := congrArg (fun x : ℝ => x^2) (lvSmallStep j)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*(j:ℝ)+2)^2)
    have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(j:ℝ)+2))
    have he := congrArg (fun x : ℝ => x*(3*((j:ℝ)+1)+1)) h
    nlinarith [show 0 ≤ (j:ℝ)*lvSmallB j^2 by positivity]

noncomputable def lvG (r j : ℕ) : ℝ := 1+9/25*((j:ℝ)/r)

lemma lvSumG (r n : ℕ) :
    ∑ j ∈ range n, lvG r j = n + 9/50*((n:ℝ)*(n-1)/r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, lvG]
    push_cast
    ring

lemma lvSumBound (r : ℕ) (hr : 0 < r) :
    (∑ i ∈ range r, ∑ l ∈ range r, lvG r (i+1)*lvG r l / (3*(r:ℝ)^2)) +
    (∑ i ∈ range r, lvG r (i+1)*lvG r r / (3*(r:ℝ)+1)) < 1 := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs : ∑ i ∈ range r, lvG r (i+1) = 59/50*(r:ℝ)+9/50 := by
    have e := lvSumG r (r+1)
    rw [sum_range_succ'] at e
    have eg : lvG r 0 = 1 := by simp [lvG]
    rw [eg] at e
    push_cast at e
    field_simp at e
    field_simp
    apply mul_left_cancel₀ h.ne'
    linarith
  have ht : ∑ i ∈ range r, lvG r i = 59/50*(r:ℝ)-9/50 := by
    rw [lvSumG]
    field_simp
    ring
  have hu : lvG r r = 34/25 := by
    rw [lvG, div_self h.ne']
    norm_num
  simp only [← sum_div, ← mul_sum, ← sum_mul, hs, ht, hu]
  field_simp
  linarith [show 0 ≤ (r:ℝ)^3 by positivity, sq_nonneg (r:ℝ)]

-- Scale the even-index product by u = 2/w and separate even and odd powers.
noncomputable def lvE (r : ℕ) (u : ℂ) (j : ℕ) : ℂ :=
  (lvSmallB j : ℂ) * ((r:ℂ)/(r+j)) * u^(2*j)
noncomputable def lvO (r : ℕ) (u : ℂ) (j : ℕ) : ℂ :=
  (lvSmallB j : ℂ) * (((r:ℂ)+1/2)/(r+j+1)) * u^(2*j+1)
noncomputable def lvDlt (r l : ℕ) : ℝ :=
  (1+1/(2*(r:ℝ)))^2*(((r:ℝ)+l)/(r+l+1))-1

lemma lvENorm (r j : ℕ) (hr : 0 < r) (hj : j ≤ r) (u : ℂ)
    (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) :
    ‖lvE r u j‖^2 * (3*(j:ℝ)+1) ≤ lvG r j ^ 2 := by
  have hb : 0 ≤ lvSmallB j := div_nonneg (lvPos _).le (by positivity)
  have he : ‖lvE r u j‖ = lvSmallB j * ((r:ℝ)/(r+j) * ‖u‖^(2*j)) := by
    unfold lvE
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
      ← Complex.ofReal_natCast r, ← Complex.ofReal_natCast j,
      ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_assoc]
  rw [he, mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (lvSmallBound j) (sq_nonneg _)).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) (lvScale r j hr hj u hu) 2)

lemma lvWeighted (r k l : ℕ) (hr : 0 < r) (hk : k ≤ r) (hl : l ≤ r) (u : ℂ)
    (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) (a : ℝ)
    (ha : a^2 ≤ (3*(k:ℝ)+1)*(3*(l:ℝ)+1)) :
    a*‖lvE r u k‖*‖lvE r u l‖ ≤ lvG r k * lvG r l := by
  have h := mul_le_mul (lvENorm r k hr hk u hu) (lvENorm r l hr hl u hu)
    (by positivity) (by positivity)
  have t := mul_le_mul_of_nonneg_left ha (show 0 ≤ ‖lvE r u k‖^2*‖lvE r u l‖^2 by positivity)
  apply le_of_sq_le_sq _ (by unfold lvG; positivity)
  linarith

lemma lvBoundary (r k : ℕ) (hr : 0 < r) (hk : k ≤ r) (u : ℂ)
    (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) :
    (2*(k:ℝ)/(k+r))*‖lvE r u k‖*‖lvE r u r‖ ≤ lvG r k*lvG r r/(3*(r:ℝ)+1) := by
  have h : (k:ℝ) ≤ r := by exact_mod_cast hk
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have t : (2*(k:ℝ)/(k+r)*(3*r+1))^2 ≤ (3*(k:ℝ)+1)*(3*(r:ℝ)+1) := by
    rw [mul_pow, sq (3*(r:ℝ)+1), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    field_simp
    linarith [mul_nonneg (show 0 ≤ 3*(k:ℝ) by positivity) (sq_nonneg ((k:ℝ)-r)),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (r:ℝ)+3*k by positivity)]
  rw [le_div_iff₀ (by positivity)]
  convert lvWeighted r k r hr hk le_rfl u hu _ t using 1
  ring

lemma lvPaired (r k l : ℕ) (hr : 0 < r) (hk : k ≤ r) (hl : l ≤ r) (hk' : 0 < k)
    (u : ℂ) (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) :
    (2*(k:ℝ)/(k+l))*‖lvE r u k‖*‖lvE r u l‖*lvDlt r l ≤
      lvG r k*lvG r l/(3*(r:ℝ)^2) := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl' : (l:ℝ) = 0 ∨ 1 ≤ (l:ℝ) := by exact_mod_cast (show l = 0 ∨ 1 ≤ l by omega)
  have ht := lvSquareBound k l hp (by positivity) hl'
  have he : (6*(k:ℝ)*(l+1/4)/(k+l))^2 ≤ (3*(k:ℝ)+1)*(3*(l:ℝ)+1) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hh := lvWeighted r k l hr hk hl u hu _ he
  refine (mul_le_mul_of_nonneg_left (lvRatioBound r l rp (by positivity)).2
    (by positivity : 0 ≤ (2*(k:ℝ)/(k+l))*‖lvE r u k‖*‖lvE r u l‖)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  convert hh using 1
  field_simp
  ring

noncomputable def lvW (k l : ℕ) : ℂ := 2*(k:ℂ)/(k+l)
noncomputable def lvV (i l : ℕ) : ℂ := (2*(i:ℂ)+1)/(i+l+1)

-- Split the square by symmetric weights so adjacent coefficients cancel.
lemma lvSym (f : ℕ → ℕ → ℂ) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range r, (f i j + f j i)) =
    2*(∑ i ∈ range r, ∑ j ∈ range r, f i j) := by
  simp only [sum_add_distrib, two_mul]
  congr 1
  exact sum_comm

lemma lvEsq (r : ℕ) (a : ℕ → ℂ) (h : a 0 = 1) :
    (∑ i ∈ range (r+1), a i)^2 =
      1 + ∑ i ∈ range r, ∑ l ∈ range (r+1), lvW (i+1) l*a (i+1)*a l := by
  let f := fun k l => lvW k l*a k*a l
  have e : ∀ k l, f k l + f l k = 2*(a k*a l) - (if k=0 ∧ l=0 then 2 else 0) := by
    intro k l
    dsimp [f, lvW]
    split
    · next ht => simp [ht.1, ht.2, h]
    · next ht =>
        have hp : (k:ℂ)+l ≠ 0 := by exact_mod_cast (show k+l ≠ 0 by omega)
        rw [add_comm (l:ℂ) k]
        field_simp
        ring
  have he := lvSym f (r+1)
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_mul, ite_and] at he
  have hzero : (∑ k ∈ range (r+1), ∑ l ∈ range (r+1),
      if k = 0 ∧ l = 0 then (2:ℂ) else 0) = 2 := by
    rw [sum_range_succ']
    simp
  have hm : (∑ k ∈ range (r+1), ∑ l ∈ range (r+1), f k l) =
      ∑ i ∈ range r, ∑ l ∈ range (r+1), lvW (i+1) l*a (i+1)*a l := by
    rw [sum_range_succ']
    simp [f, lvW]
  rw [hm] at he
  simp only [ite_and] at hzero
  rw [hzero] at he
  linear_combination he/2

lemma lvOsq (r : ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ range r, a i)^2 = ∑ i ∈ range r, ∑ l ∈ range r, lvV i l*a i*a l := by
  let f := fun i l => lvV i l*a i*a l
  have e : ∀ i l, f i l + f l i = 2*(a i*a l) := by
    intro i l
    dsimp [f, lvV]
    have hp := lvDen i l
    rw [add_comm (l:ℂ) i]
    field_simp
    ring
  have he := lvSym f r
  simp only [e, ← mul_sum, ← sum_mul] at he
  change _ = ∑ i ∈ range r, ∑ l ∈ range r, f i l
  linear_combination he/2

lemma lvPairEq (r i l : ℕ) (hr : 0 < r) (u : ℂ) :
    lvV i l*lvO r u i*lvO r u l =
      lvW (i+1) l*lvE r u (i+1)*lvE r u l*(1+(lvDlt r l : ℂ)) := by
  have h : (2*(i:ℂ)+2)*(lvSmallB (i+1) : ℂ) = (2*i+1)*(lvSmallB i : ℂ) := by
    exact_mod_cast lvSmallStep i
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrl : (r:ℂ)+l ≠ 0 := by exact_mod_cast (show r+l ≠ 0 by omega)
  have hri := lvDen r i
  have hrl' := lvDen r l
  have hil := lvDen i l
  unfold lvV lvW lvO lvE lvDlt
  push_cast
  rw [show (i:ℂ)+1+l = i+l+1 by ring, show (r:ℂ)+(i+1)=r+i+1 by ring,
    show 2*(i+1) = 2*i+2 by omega, pow_add, pow_add, pow_add]
  rw [show (lvSmallB (i+1) : ℂ) = (2*i+1)*(lvSmallB i : ℂ)/(2*i+2) by
    apply (eq_div_iff (by exact_mod_cast (show 2*i+2 ≠ 0 by omega))).mpr
    rw [mul_comm]; exact h]
  have h2 : 2*(i:ℂ)+2 ≠ 0 := by exact_mod_cast (show 2*i+2 ≠ 0 by omega)
  field_simp
  ring

noncomputable def lvTerm (r : ℕ) (u : ℂ) (i l : ℕ) :=
  lvW (i+1) l*lvE r u (i+1)*lvE r u l

lemma lvTermNorm (r i l : ℕ) (u : ℂ) :
    ‖lvTerm r u i l‖ = (2*((i+1:ℕ):ℝ)/(((i+1:ℕ):ℝ)+l))*‖lvE r u (i+1)‖*‖lvE r u l‖ := by
  have h : lvW (i+1) l = ↑(2*((i+1:ℕ):ℝ)/(((i+1:ℕ):ℝ)+l)) := by
    unfold lvW
    push_cast
    rfl
  rw [lvTerm, h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma lvDisk (r : ℕ) (hr : 0 < r) (u : ℂ) (hu : ‖u‖ ≤ 1+1/(2*(r:ℝ)+1)) :
    (∑ k ∈ range (r+1), lvE r u k) + (∑ i ∈ range r, lvO r u i) ≠ 0 := by
  let P := fun i l => lvTerm r u i l * (lvDlt r l : ℂ)
  have he : lvE r u 0 = 1 := by
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [lvE,lvSmallB,lvC,hn]
  have heq := lvEsq r (lvE r u) he
  have ho := lvOsq r (lvO r u)
  have hh : (∑ i ∈ range r, ∑ l ∈ range (r+1), lvTerm r u i l) =
      (∑ i ∈ range r, ∑ l ∈ range r, lvTerm r u i l) + ∑ i ∈ range r, lvTerm r u i r := by
    simp only [sum_range_succ (n := r), sum_add_distrib]
  have hv : (∑ i ∈ range r, ∑ l ∈ range r, lvV i l*lvO r u i*lvO r u l) =
      (∑ i ∈ range r, ∑ l ∈ range r, lvTerm r u i l) + ∑ i ∈ range r, ∑ l ∈ range r, P i l := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    rw [lvPairEq r i l hr, mul_add, mul_one]
    rfl
  rw [hv] at ho
  unfold lvTerm at hh
  rw [hh] at heq
  intro hz
  have he' : (1:ℂ) = (∑ i ∈ range r, ∑ l ∈ range r, P i l) - ∑ i ∈ range r, lvTerm r u i r := by
    rw [eq_neg_of_add_eq_zero_left hz, neg_sq, ho] at heq
    unfold lvTerm at *
    linear_combination -heq
  have hlt := lvSumBound r hr
  have hl : ‖(1:ℂ)‖ < 1 := by
    rw [he']
    refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hlt
    · refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i hi
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro l hl
      have hp : 0 ≤ lvDlt r l := (lvRatioBound r l (by positivity) (by positivity)).1
      unfold P
      rw [norm_mul, lvTermNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      exact lvPaired r (i+1) l hr (mem_range.mp hi) (mem_range.mp hl).le (by omega) u hu
    · refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i hi
      rw [lvTermNorm]
      exact lvBoundary r (i+1) hr (mem_range.mp hi) u hu
  simp at hl

lemma lvScaleId (w : ℂ) (hw : w ≠ 0) (j : ℕ) :
    (lvSmallB j : ℂ)*(2/w)^(2*j) = lvB j / w^(2*j) := by
  unfold lvSmallB lvB
  push_cast
  rw [div_pow, pow_mul 2 2 j, show (2:ℂ)^2 = 4 by norm_num]
  field_simp

lemma lvTsum (w : ℂ) (hw : w ≠ 0) (a j : ℕ) :
    lvT w a j / w^(2*j) =
    ∑ i ∈ range (j+1), lvB i / w^(2*i) / ((a:ℂ)+i) := by
  induction j with
  | zero => simp [lvT]
  | succ j ih =>
    rw [lvT, sum_range_succ, ← ih, show 2*(j+1) = 2*j+2 by omega, pow_add]
    push_cast
    rw [show (a:ℂ)+(j+1) = a+j+1 by ring]
    field_simp

lemma lvAE (w : ℂ) (hw : w ≠ 0) (r : ℕ) :
    lvA w r / w^(2*(r+1)) = ∑ i ∈ range (r+1+1), lvE (r+1) (2/w) i := by
  have h : lvA w r = ((r:ℂ)+1)*lvT w (r+1) (r+1) := by
    rw [lvA, lvT]
    push_cast
    have hn := lvDen (r+1) r
    push_cast at hn
    field_simp
    ring
  rw [h, mul_div_assoc, lvTsum w hw, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold lvE
  rw [mul_right_comm (lvSmallB i : ℂ), lvScaleId w hw]
  push_cast
  ring

lemma lvKO (w : ℂ) (hw : w ≠ 0) (r : ℕ) :
    w*lvK w r / w^(2*(r+1)) = ∑ i ∈ range (r+1), lvO (r+1) (2/w) i := by
  rw [show w*lvK w r / w^(2*(r+1)) =
      ((2*(r:ℂ)+3)/w)*(lvT w (r+2) r / w^(2*r)) by
        rw [lvK, show 2*(r+1) = 2*r+2 by omega, pow_add]
        field_simp]
  rw [lvTsum w hw, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold lvO
  rw [pow_succ, ← mul_assoc, mul_right_comm (lvSmallB i : ℂ), lvScaleId w hw]
  push_cast
  rw [show (r:ℂ)+1+i+1 = r+2+i by ring]
  ring

lemma lvEvenDone (z y w : ℂ) (hs : z+y=w) (hp : z*y=1) (r : ℕ)
    (h : lvR (r+1) ≤ ‖w‖) (hm : lvH z w (2*(r+1)) = 0) : False := by
  have hw := (lvRpos (r+1)).trans_le h
  have hn := norm_pos_iff.mp hw
  have hu : ‖2/w‖ ≤ 1+1/(2*((r+1:ℕ):ℝ)+1) := by
    rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (div_le_div_of_nonneg_left (by norm_num) (lvRpos _) h).trans ?_
    rw [div_le_iff₀ (lvRpos _)]
    unfold lvR
    push_cast
    field_simp
    linarith
  have hf := (lvForms z y w hs hp r).2
  unfold lvF at hf
  rw [hm, zero_mul] at hf
  apply lvDisk (r+1) (by omega) (2/w) hu
  rw [← lvAE w hn, ← lvKO w hn, ← add_div, (mul_eq_zero.mp hf.symm).resolve_left (lvBne _), zero_div]

lemma lvAtZero (n : ℕ) : lvP n 0 = 1 := by
  rw [lvP, sum_range_succ']
  simp

lemma lvAtOne (n : ℕ) : lvP n 1 ≠ 0 := by
  have h : 0 < ∑ j ∈ range (n+1), n.choose (j/2) := by
    rw [sum_range_succ']
    simp
  simpa [lvP] using (show ((∑ j ∈ range (n+1), n.choose (j/2) : ℕ) : ℂ) ≠ 0 by exact_mod_cast h.ne')

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hk hkn z hn hm
  simp only [lvReverse] at hn hm
  have hz : z ≠ 0 := by
    intro h
    rw [h, lvAtZero] at hn
    exact one_ne_zero hn
  have h1 : z ≠ 1 := fun h => lvAtOne n (h ▸ hn)
  rw [lvTransfer _ z hz] at hn hm
  have hn' := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hz)
  have hm' := (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hz)
  let r := (n-k)/2
  have hw := lvCommon z (z+z⁻¹) (n-k) n r (by omega) (by dsimp [r]; omega) h1 hm' hn'
  rcases (show n-k = 2*r+1 ∨ n-k = 0 ∨ n-k = 2*(r-1+1) by dsimp [r]; omega) with h|h|h
  · rw [h] at hm'
    exact lvOddDone z z⁻¹ _ rfl (mul_inv_cancel₀ hz) r hw hm'
  · rw [h, lvH] at hm'
    exact (one_ne_zero hm').elim
  · have hpos : r-1+1 = r := by omega
    rw [h] at hm'
    exact (lvEvenDone z z⁻¹ _ rfl (mul_inv_cancel₀ hz) (r-1) (by rw [hpos]; exact hw) hm').elim
