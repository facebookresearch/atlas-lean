/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationBijOnMallowsT

/-!
# Tests for Hida's bijection onto the Mallows representations

All six possible transitions between odd letters are checked. A nonconstant admissible
periodic sequence maps to the constant middle word, and concrete real inputs exercise
the three branches of the Mallows path construction. The three parts of
`bijOn_mallowsT` (maps-to, injectivity and surjectivity) are then applied to these
concrete instances.
-/

open MetaMathlibExt

example : mallowsTLetter true .OL .OL = .L := by decide
example : mallowsTLetter true .OR .OR = .R := by decide
example : mallowsTLetter false .OL .OL = .R := by decide
example : mallowsTLetter false .OR .OR = .L := by decide
example : mallowsTLetter false .OL .OR = .M := by decide
example : mallowsTLetter false .OR .OL = .M := by decide

private def periodicParity (n : ℕ) : MallowsParityLetter :=
  if n % 4 = 0 then .OL else if n % 4 = 1 then .ER else if n % 4 = 2 then .OR else .EL

private lemma periodicParity_eq_OL {n : ℕ} : periodicParity n = .OL ↔ n % 4 = 0 := by
  simp only [periodicParity]
  split_ifs <;> simp_all

private lemma periodicParity_eq_OR {n : ℕ} : periodicParity n = .OR ↔ n % 4 = 2 := by
  simp only [periodicParity]
  split_ifs <;> simp_all

private lemma periodicParity_odd {n : ℕ} :
    periodicParity n = .OL ∨ periodicParity n = .OR ↔ n % 2 = 0 := by
  rw [periodicParity_eq_OL, periodicParity_eq_OR]
  omega

private lemma periodicParity_admissible : periodicParity ∈ mallowsAdmissible := by
  refine ⟨by simp [periodicParity], ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
    have hs : (j + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    simp only [periodicParity]
    split_ifs <;> simp_all <;> omega
  · rintro ⟨j₀, h⟩
    have he := h (4 * j₀ + 2) (by omega)
    rw [periodicParity_eq_OL] at he
    omega
  · rintro ⟨j₀, h⟩
    have he := h (4 * j₀) (by omega)
    rw [periodicParity_eq_OR] at he
    omega
  · rintro ⟨j₀, h⟩
    have h₀ := (h 0).1
    have h₁ := (h 1).1
    rw [periodicParity_eq_OL] at h₀ h₁
    omega
  · rintro ⟨j₀, h⟩
    have h₀ := (h 0).1
    have h₁ := (h 1).1
    rw [periodicParity_eq_OR] at h₀ h₁
    omega

private lemma periodicParity_oddIndex (i : ℕ) : mallowsOddIndex periodicParity i = 2 * i := by
  have hinf : {j | periodicParity j = .OL ∨ periodicParity j = .OR}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨2 * (n + 1), ?_, by omega⟩
    change periodicParity (2 * (n + 1)) = .OL ∨ periodicParity (2 * (n + 1)) = .OR
    rw [periodicParity_odd]
    omega
  have h := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
    (p := fun j => periodicParity j = .OL ∨ periodicParity j = .OR) (fun n => 2 * n)
    (fun j hj => by
      rw [Set.mem_ofPred, periodicParity_odd] at hj
      refine ⟨j / 2, fun hf => (hinf hf).elim, ?_⟩
      change 2 * (j / 2) = j
      omega)
    (fun n _ => by
      rw [Set.mem_ofPred, periodicParity_odd]
      change (2 * n) % 2 = 0
      omega)
    (fun a _ b _ hab => by change 2 * a < 2 * b; omega)
  exact (h (fun hf => (hinf hf).elim)).symm

example : periodicParity ∈ mallowsAdmissible := periodicParity_admissible

private lemma mallowsT_periodicParity : mallowsT periodicParity = fun _ => .M := by
  funext i
  simp only [mallowsT, periodicParity_oddIndex]
  have hgap : ¬ (2 * (i + 1) = 2 * i + 1) := by omega
  simp only [hgap, decide_false, mallowsTLetter, Bool.false_eq_true, ↓reduceIte]
  have hi : i % 2 < 2 := Nat.mod_lt _ (by decide)
  have h₀ : (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 2 := by omega
  rcases h₀ with h₀ | h₀
  · have h₁ : (2 * (i + 1)) % 4 = 2 := by omega
    simp [periodicParity, h₀, h₁]
  · have h₁ : (2 * (i + 1)) % 4 = 0 := by omega
    simp [periodicParity, h₀, h₁]

example : mallowsRep (1 / 3) 0 = .L := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsInsert, natPairToReal]

example : mallowsRep (3 / 5) 0 = .M := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsInsert, natPairToReal]

example : mallowsRep (3 / 4) 0 = .R := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsInsert, natPairToReal]

private noncomputable abbrev radical := Real.sqrt 2
private noncomputable abbrev point := 2 - radical
private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)
private noncomputable def err (a : ℕ × ℕ) : ℝ := point * a.2 - a.1

-- The ratio of the endpoint errors alternates between √2 and its reciprocal.
private def MiddleGap (g : Gap) : Prop :=
  0 < g.1.2 ∧ 0 < g.2.2 ∧ (g.1.1 + g.2.1) % 2 = 1 ∧
    0 < err g.1 ∧ err g.2 < 0 ∧
      (if g.1.1 % 2 = 0 then err g.1 = radical * (-err g.2)
       else -err g.2 = radical * err g.1)

private lemma middleGap_step {g : Gap} (h : MiddleGap g) :
    mallowsChoose point g = .M ∧ MiddleGap (mallowsChild g .M) := by
  obtain ⟨ha, hb, hsum, hleft, hright, hratio⟩ := h
  have hsq : radical ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ radical := Real.sqrt_nonneg _
  have hsmall : 1 < radical := by nlinarith
  have hlarge : radical < 2 := by nlinarith
  let p := (mallowsInsert g.1 g.2).1
  let q := (mallowsInsert g.1 g.2).2
  have hd : 0 < p.2 ∧ 0 < q.2 := by
    dsimp [p, q, mallowsInsert]
    split <;> simp <;> omega
  have next : 0 < err p ∧ err q < 0 ∧
      (if p.1 % 2 = 0 then err p = radical * (-err q) else -err q = radical * err p) ∧
      (p.1 + q.1) % 2 = 1 := by
    by_cases he : g.1.1 % 2 = 0
    · rw [ite_eq_left he] at hratio
      have heq : err p = err g.1 + err g.2 ∧ err q = err g.1 + 2 * err g.2 := by
        constructor <;> simp [p, q, err, mallowsInsert, he] <;> ring
      have hp : p.1 % 2 ≠ 0 := by
        simpa [p, mallowsInsert, he] using (by omega : (g.1.1 + g.2.1) % 2 ≠ 0)
      rw [ite_eq_right hp, heq.1, heq.2, hratio]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [mul_lt_mul_of_pos_right hsmall (neg_pos.mpr hright)]
      · linarith [mul_lt_mul_of_pos_right hlarge (neg_pos.mpr hright)]
      · linear_combination (err g.2) * hsq
      · simp only [p, q, mallowsInsert, he, ↓reduceIte]; omega
    · rw [ite_eq_right he] at hratio
      have heq : err p = 2 * err g.1 + err g.2 ∧ err q = err g.1 + err g.2 := by
        constructor <;> simp [p, q, err, mallowsInsert, he] <;> ring
      have hp : p.1 % 2 = 0 := by simp only [p, mallowsInsert, he, ↓reduceIte]; omega
      rw [ite_eq_left hp, heq.1, heq.2, show err g.2 = -(radical * err g.1) by linarith]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [mul_lt_mul_of_pos_right hlarge hleft]
      · linarith [mul_lt_mul_of_pos_right hsmall hleft]
      · linear_combination -(err g.1) * hsq
      · simp only [p, q, mallowsInsert, he, ↓reduceIte]; omega
  obtain ⟨hp, hq, hratio', hsum'⟩ := next
  have h₁ : natPairToReal p < point := (div_lt_iff₀ (by exact_mod_cast hd.1)).2 (sub_pos.mp hp)
  have h₂ : point < natPairToReal q := (lt_div_iff₀ (by exact_mod_cast hd.2)).2 (sub_neg.mp hq)
  exact ⟨by unfold mallowsChoose; rw [ite_eq_right h₁.not_gt, ite_eq_left h₂],
    hd.1, hd.2, hsum', hp, hq, hratio'⟩

private lemma middleRep : mallowsRep point = fun _ => .M := by
  have base : MiddleGap ((0, 1), (1, 1)) := by
    have hsq : radical ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ radical := Real.sqrt_nonneg _
    norm_num [MiddleGap, err, point]
    constructor <;> nlinarith
  have walk (i : ℕ) : MiddleGap (mallowsInterval point i) := by
    induction i with
    | zero => exact base
    | succ i ih => rw [mallowsInterval, (middleGap_step ih).1]; exact (middleGap_step ih).2
  exact funext fun i => (middleGap_step (walk i)).1

example : mallowsT periodicParity = mallowsRep (2 - Real.sqrt 2) :=
  mallowsT_periodicParity.trans middleRep.symm

/-- Maps-to: the constant middle word is the Mallows representation of an irrational number
of `(0, 1)`. -/
example : ∃ α : ℝ, (α ∈ Set.Ioo 0 1 ∧ Irrational α) ∧ mallowsRep α = fun _ => .M := by
  obtain ⟨α, hα, h⟩ := bijOn_mallowsT.mapsTo periodicParity_admissible
  exact ⟨α, hα, h.trans mallowsT_periodicParity⟩

/-- Injectivity: the periodic sequence is the only admissible preimage of the constant middle
word. -/
example (x : ℕ → MallowsParityLetter) (hx : x ∈ mallowsAdmissible)
    (h : mallowsT x = fun _ => .M) : x = periodicParity :=
  bijOn_mallowsT.injOn hx periodicParity_admissible (h.trans mallowsT_periodicParity.symm)

/-- Surjectivity: the Mallows representation of `2 - √2` has an admissible preimage. -/
example : ∃ x ∈ mallowsAdmissible, mallowsT x = mallowsRep (2 - Real.sqrt 2) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hirr : Irrational (2 - Real.sqrt 2) := by
    simpa using irrational_sqrt_two.natCast_sub 2
  exact bijOn_mallowsT.surjOn
    ⟨2 - Real.sqrt 2, ⟨⟨by nlinarith, by nlinarith⟩, hirr⟩, rfl⟩

-- Repeat the initial odd letter once. The new sequence starts OL, OL instead of OL, ER.
private def prefixed (j : ℕ) : MallowsParityLetter := periodicParity (j - 1)

private lemma prefixed_admissible : prefixed ∈ mallowsAdmissible := by
  have hx := periodicParity_admissible
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · decide
    · exact hx.2.1 j
  · rintro ⟨n, hn⟩
    exact hx.2.2.1 ⟨n, fun j hj => hn (j + 1) (by omega)⟩
  · rintro ⟨n, hn⟩
    exact hx.2.2.2.1 ⟨n, fun j hj => hn (j + 1) (by omega)⟩
  all_goals rintro ⟨n, hn⟩
  · apply hx.2.2.2.2.1
    refine ⟨n + 1, fun t => ?_⟩
    simpa only [prefixed, show n + 2 * (t + 1) - 1 = n + 1 + 2 * t by omega,
      show n + 2 * (t + 1) + 1 - 1 = n + 1 + 2 * t + 1 by omega] using hn (t + 1)
  · apply hx.2.2.2.2.2
    refine ⟨n + 1, fun t => ?_⟩
    simpa only [prefixed, show n + 2 * (t + 1) - 1 = n + 1 + 2 * t by omega,
      show n + 2 * (t + 1) + 1 - 1 = n + 1 + 2 * t + 1 by omega] using hn (t + 1)

example : mallowsT prefixed ≠ mallowsT periodicParity := by
  intro h
  have he := bijOn_mallowsT.injOn prefixed_admissible periodicParity_admissible h
  exact (by decide : prefixed 1 ≠ periodicParity 1) (congrFun he 1)
