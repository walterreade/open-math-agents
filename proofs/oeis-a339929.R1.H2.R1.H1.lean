import OMAReductions.R_oeis_a339929_R1_H2_R1

open OMA.S_oeis_a339929

theorem OMA.solution : OMA.R_oeis_a339929_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  set k : ℕ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀)
  have hk_eps : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hε).mp hk_gt
    linarith
  obtain ⟨B, hB⟩ := h k hk1
  refine ⟨max B 1, fun n hn1 hn2 => ?_⟩
  have hBn1 : B ≤ a n := le_trans (le_max_left B 1) hn1
  have hBn2 : B ≤ a (n + 1) := le_trans (le_max_left B 1) hn2
  have han_pos : (0 : ℝ) < (a n : ℝ) := by
    have : 1 ≤ a n := le_trans (le_max_right B 1) hn1
    exact_mod_cast (by omega : 0 < a n)
  obtain ⟨hup, hlo⟩ := hB n hBn1 hBn2
  have hupR : (k : ℝ) * (a (n + 1) : ℝ) ≤ ((k : ℝ) + 1) * (a n : ℝ) := by exact_mod_cast hup
  have hloR : (k : ℝ) * (a n : ℝ) ≤ ((k : ℝ) + 1) * (a (n + 1) : ℝ) := by exact_mod_cast hlo
  rw [abs_le]
  have hdiv_up : (a (n + 1) : ℝ) / (a n : ℝ) - 1 ≤ 1 / (k : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ han_pos]
    have h1 : (k : ℝ) * (a (n + 1) : ℝ) ≤ (k : ℝ) * ((1 / (k : ℝ) + 1) * (a n : ℝ)) := by
      have : (k : ℝ) * ((1 / (k : ℝ) + 1) * (a n : ℝ)) = ((k : ℝ) + 1) * (a n : ℝ) := by
        field_simp [hk_pos.ne']
        ring
      linarith
    exact le_of_mul_le_mul_left h1 hk_pos
  have hdiv_lo : -(1 / (k : ℝ)) ≤ (a (n + 1) : ℝ) / (a n : ℝ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ han_pos]
    have h1 : ((k : ℝ) + 1) * ((-(1 / (k : ℝ)) + 1) * (a n : ℝ)) ≤ ((k : ℝ) + 1) * (a (n + 1) : ℝ) := by
      have h2 : ((k : ℝ) + 1) * (-(1 / (k : ℝ)) + 1) ≤ (k : ℝ) := by
        have h3 : ((k : ℝ) + 1) * (-(1 / (k : ℝ)) + 1) = (k : ℝ) - 1 / (k : ℝ) := by
          field_simp [hk_pos.ne']
          ring
        have : 0 < 1 / (k : ℝ) := by positivity
        linarith
      nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  constructor <;> linarith
