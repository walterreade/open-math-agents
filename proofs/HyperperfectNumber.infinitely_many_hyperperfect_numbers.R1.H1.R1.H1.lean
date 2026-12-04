import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

private lemma geom_sum_id (q e : ℕ) (hq : 1 ≤ q) :
    q ^ e = (q - 1) * (∑ i ∈ Finset.range e, q ^ i) + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hq1 : q = (q - 1) + 1 := by omega
    calc q ^ e * q = q ^ e * ((q - 1) + 1) := by rw [← hq1]
      _ = (q - 1) * q ^ e + q ^ e := by ring
      _ = (q - 1) * q ^ e + ((q - 1) * ∑ i ∈ Finset.range e, q ^ i + 1) := by rw [← ih]
      _ = (q - 1) * ∑ i ∈ Finset.range e, q ^ i + (q - 1) * q ^ e + 1 := by ring

theorem OMA.solution : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  intro h B
  rcases h B with h1 | ⟨r, e, he, hB, hp, hq⟩
  · exact Or.inl h1
  · right
    refine ⟨2 * r + 3, e, by omega, he, le_max_iff.2 hB, hp, ?_⟩
    have hgid := geom_sum_id (2 * r + 3) e (by omega)
    have hmul : (2 * r + 3) ^ (e + 1) =
        (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1 + (2 * r + 3 - 1) := by
      rw [pow_succ', hgid]
      have hsub : 2 * r + 3 - 1 = 2 * r + 2 := by omega
      rw [hsub]
      ring
    rwa [hmul, Nat.add_sub_cancel]
