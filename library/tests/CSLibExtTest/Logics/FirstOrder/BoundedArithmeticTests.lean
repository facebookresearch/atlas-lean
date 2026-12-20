/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.BoundedArithmetic

@[expose] public section

/-!
# Tests for Buss's bounded arithmetic theories

The standard model `ℕ` computes `|x|`, `⌊x/2⌋` and `x # y` as intended; concrete formulas fall
in the classes `Σ^b_0`, `Σ^b_1` and `Π^b_1` through each kind of clause, and a formula with an
unbounded quantifier is not sharply bounded; and `ℕ` satisfies the 32 axioms of `BASIC` and
every IND, PIND and LIND axiom, so that it is a model of `S^i_2`, `T^i_2`, `S_2` and `T_2` and
these theories are consistent.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOL.BoundedArithmetic

namespace CSLibExtTest.Logics.FirstOrder.BoundedArithmetic

/-! ### The standard model -/

/-- `|5| = 3`: the binary representation `101` of `5` has three digits. -/
example : (tLength (tSucc (tSucc (tSucc (tSucc (tSucc tZero))))) : BussLanguage.Term Empty).realize
    Empty.elim = 3 := by
  simp only [realize_tLength, realize_tSucc, realize_tZero]
  decide

/-- `|0| = 0`. -/
example : (tLength tZero : BussLanguage.Term Empty).realize Empty.elim = 0 := by
  simp

/-- `⌊7/2⌋ = 3`. -/
example : (tHalf (tAdd (tSucc (tSucc (tSucc tZero))) (tSucc (tSucc (tSucc (tSucc tZero))))) :
    BussLanguage.Term Empty).realize Empty.elim = 3 := by
  simp

/-- `3 # 2 = 2 ^ (|3| · |2|) = 2 ^ 4 = 16`. -/
example : (tSmash (tSucc (tSucc (tSucc tZero))) (tSucc (tSucc tZero)) :
    BussLanguage.Term Empty).realize Empty.elim = 16 := by
  simp only [realize_tSmash, realize_tSucc, realize_tZero]
  decide

/-! ### The classes `Σ^b_0`, `Σ^b_1` and `Π^b_1` -/

/-- The free variable `x` of a formula with one free variable, under `n` bound variables. -/
abbrev x₀ {n : ℕ} : BussLanguage.Term (Fin 1 ⊕ Fin n) := Term.var (Sum.inl 0)

/-- `(∀y ≤ |x|) y ≤ x` has only a sharply bounded quantifier. -/
example : IsSharplyBounded
    (boundedAll (tLength x₀) (Term.le (&0) x₀) : BussLanguage.Formula (Fin 1)) :=
  .sharpAll _ (.of_isQF (.of_isAtomic (.rel _ _)))

/-- The sentence `∀x x = x`, whose quantifier is unbounded, is not sharply bounded. -/
example : ¬ IsSharplyBounded (∀' (&0 =' &0) : BussLanguage.Sentence) := by
  intro h
  rcases h with h | _ | _ | _
  rcases h with _ | ⟨⟨⟩⟩ | _

/-- `¬(∀y ≤ |x|) y ≤ x → (∃y ≤ |x|) y = x`, which is not in prenex form, has only sharply bounded
quantifiers. -/
example : IsSharplyBounded
    (∼(boundedAll (tLength x₀) (Term.le (&0) x₀)) ⟹ boundedEx (tLength x₀) (&0 =' x₀) :
      BussLanguage.Formula (Fin 1)) :=
  .imp (.imp (.sharpAll _ (.of_isQF (.of_isAtomic (.rel _ _)))) (.of_isQF .falsum))
    (.sharpEx _ (.of_isQF (.of_isAtomic (.equal _ _))))

/-- `(∃y ≤ x # x)(∀z ≤ |x|) z ≤ y` is `Σ^b_1`: a bounded existential quantifier in front of a
sharply bounded universal one. -/
example : IsSigmaB 1
    (boundedEx (tSmash x₀ x₀) (boundedAll (tLength x₀) (Term.le (&1) (&0))) :
      BussLanguage.Formula (Fin 1)) :=
  .ex _ (.sharpAll _ (.of_isPiB (.of_isSharplyBounded (.of_isQF (.of_isAtomic (.rel _ _))))))

/-- The negation `¬(∃y ≤ x # x) y = x` of a `Σ^b_1` formula is `Π^b_1`. -/
example : IsPiB 1
    (∼(boundedEx (tSmash x₀ x₀) (&0 =' x₀)) : BussLanguage.Formula (Fin 1)) :=
  .imp (.ex _ (.of_isPiB (.of_isSharplyBounded (.of_isQF (.of_isAtomic (.equal _ _))))))
    (.of_isSigmaB (.of_isSharplyBounded (.of_isQF .falsum)))

/-- `(∀y ≤ x)(∃z ≤ |y|) z = z` is `Π^b_1`: a bounded universal quantifier in front of a sharply
bounded existential one. -/
example : IsPiB 1
    (boundedAll x₀ (boundedEx (tLength (&0)) (&1 =' &1)) : BussLanguage.Formula (Fin 1)) :=
  .all _ (.sharpEx _ (.of_isSigmaB (.of_isSharplyBounded (.of_isQF (.of_isAtomic (.equal _ _))))))

/-! ### The standard model satisfies the theories -/

private theorem clog_two_mul_add_one {x : ℕ} (hx : x ≠ 0) :
    Nat.clog 2 (2 * x + 1) = Nat.clog 2 (x + 1) + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega), show (2 * x + 1 + 2 - 1) / 2 = x + 1 by omega]

private theorem clog_two_mul_add_two (x : ℕ) :
    Nat.clog 2 (2 * x + 1 + 1) = Nat.clog 2 (x + 1) + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega),
    show (2 * x + 1 + 1 + 2 - 1) / 2 = x + 1 by omega]

private theorem clog_half {x : ℕ} (hx : x ≠ 0) :
    Nat.clog 2 (x + 1) = Nat.clog 2 (x / 2 + 1) + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega), show (x + 1 + 2 - 1) / 2 = x / 2 + 1 by omega]

private theorem clog_two_pow_add_one (m : ℕ) : Nat.clog 2 (2 ^ m + 1) = m + 1 := by
  have h := Nat.one_le_two_pow (n := m)
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num), pow_succ]
    omega
  · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
    omega

/-- `ℕ` satisfies the 32 axioms of `BASIC`. -/
theorem nat_models_BASIC : ∀ σ ∈ BASIC, ℕ ⊨ σ := by
  intro σ hσ
  simp only [BASIC, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals simp only [Sentence.Realize, BoundedFormula.realize_alls]
  all_goals
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_le, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, realize_tZero, realize_tSucc, realize_tLength, realize_tHalf, realize_tAdd,
      realize_tMul, realize_tSmash, zero_add, Nat.reduceAdd]
  · intro xs h; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · exact Nat.clog_one_right 2
  · intro xs hx
    exact ⟨clog_two_mul_add_one hx, clog_two_mul_add_two _⟩
  · exact Nat.clog_eq_one le_rfl le_rfl
  · intro xs h
    exact Nat.clog_mono_right 2 (by omega)
  · intro xs
    exact clog_two_pow_add_one _
  · intro xs
    simp
  · intro xs hx
    rw [Nat.clog_eq_one le_rfl le_rfl, clog_two_mul_add_one hx, clog_two_mul_add_two]
    constructor <;> ring
  · intro xs
    rw [Nat.mul_comm]
  · intro xs h
    rw [h]
  · intro xs h
    rw [h, Nat.add_mul, Nat.pow_add]
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; omega
  · intro xs; simp
  · intro xs; ring
  · intro xs; ring
  · intro xs; ring
  · intro xs h
    exact Nat.mul_le_mul_left_iff (by omega)
  · intro xs hx
    exact clog_half hx
  · intro xs; omega

/-- `ℕ` satisfies every IND axiom. -/
theorem nat_models_indAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) :
    ℕ ⊨ indAxiom φ := by
  rw [Sentence.Realize, indAxiom, BoundedFormula.realize_alls]
  intro ys
  rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_inf,
    realize_instantiate_formula, realize_all_formula, realize_all_formula]
  rintro ⟨hbase, hstep⟩ a
  induction a with
  | zero => simpa using hbase
  | succ n ih =>
    have h := (realize_substBoundFormula _ φ ys fun _ => n).mp
      (BoundedFormula.realize_imp.mp (hstep n) ih)
    have hupd : Function.update (fun _ : Fin 1 => n) 0
        ((tAdd (&0) (tSucc tZero) : BussLanguage.Term (Fin k ⊕ Fin 1)).realize
          (Sum.elim ys fun _ => n)) = fun _ => n + 1 := by
      funext j
      rw [Fin.fin_one_eq_zero j]
      simp
    rwa [hupd] at h

/-- `ℕ` satisfies every PIND axiom. -/
theorem nat_models_pindAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) :
    ℕ ⊨ pindAxiom φ := by
  rw [Sentence.Realize, pindAxiom, BoundedFormula.realize_alls]
  intro ys
  rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_inf,
    realize_instantiate_formula, realize_all_formula, realize_all_formula]
  rintro ⟨hbase, hstep⟩ a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa using hbase
    · have h := BoundedFormula.realize_imp.mp (hstep a)
      apply h
      rw [realize_substBoundFormula]
      have hupd : Function.update (fun _ : Fin 1 => a) 0
          ((tHalf (&0) : BussLanguage.Term (Fin k ⊕ Fin 1)).realize
            (Sum.elim ys fun _ => a)) = fun _ => a / 2 := by
        funext j
        rw [Fin.fin_one_eq_zero j]
        simp
      rw [hupd]
      exact ih (a / 2) (Nat.div_lt_self ha (by norm_num))

/-- `ℕ` satisfies every LIND axiom. -/
theorem nat_models_lindAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) :
    ℕ ⊨ lindAxiom φ := by
  rw [Sentence.Realize, lindAxiom, BoundedFormula.realize_alls]
  intro ys
  rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_inf,
    realize_instantiate_formula, realize_all_formula, realize_all_formula]
  rintro ⟨hbase, hstep⟩ a
  have hall : ∀ m : ℕ, φ.Realize ys fun _ => m := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ n ih =>
      have h := (realize_substBoundFormula _ φ ys fun _ => n).mp
        (BoundedFormula.realize_imp.mp (hstep n) ih)
      have hupd : Function.update (fun _ : Fin 1 => n) 0
          ((tAdd (&0) (tSucc tZero) : BussLanguage.Term (Fin k ⊕ Fin 1)).realize
            (Sum.elim ys fun _ => n)) = fun _ => n + 1 := by
        funext j
        rw [Fin.fin_one_eq_zero j]
        simp
      rwa [hupd] at h
  rw [realize_substBoundFormula]
  have hupd : Function.update (fun _ : Fin 1 => a) 0
      ((tLength (&0) : BussLanguage.Term (Fin k ⊕ Fin 1)).realize
        (Sum.elim ys fun _ => a)) = fun _ => Nat.clog 2 (a + 1) := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    simp
  rw [hupd]
  exact hall _

/-- `ℕ` is a model of `S^i_2` for every `i`. -/
theorem nat_models_S2i (i : ℕ) : ℕ ⊨ S2i i := by
  refine (Theory.model_iff _).mpr fun σ hσ => ?_
  rcases hσ with hσ | ⟨k, φ, -, rfl⟩
  · exact nat_models_BASIC σ hσ
  · exact nat_models_pindAxiom φ

/-- `ℕ` is a model of `T^i_2` for every `i`. -/
theorem nat_models_T2i (i : ℕ) : ℕ ⊨ T2i i := by
  refine (Theory.model_iff _).mpr fun σ hσ => ?_
  rcases hσ with hσ | ⟨k, φ, -, rfl⟩
  · exact nat_models_BASIC σ hσ
  · exact nat_models_indAxiom φ

/-- `ℕ` is a model of `S_2` and of `T_2`, so both theories are consistent. -/
example : (ℕ ⊨ S2) ∧ (ℕ ⊨ T2) := by
  refine ⟨(Theory.model_iff _).mpr fun σ hσ => ?_, (Theory.model_iff _).mpr fun σ hσ => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
    exact (nat_models_S2i i).realize_of_mem σ hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
    exact (nat_models_T2i i).realize_of_mem σ hi

/-- `S^1_2` has the nonempty model `ℕ`, so it is satisfiable. -/
example : (S2i 1).IsSatisfiable :=
  have := nat_models_S2i 1
  Theory.Model.isSatisfiable ℕ

end CSLibExtTest.Logics.FirstOrder.BoundedArithmetic
