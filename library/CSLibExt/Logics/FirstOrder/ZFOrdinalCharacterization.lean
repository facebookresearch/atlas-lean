/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFVonNeumannOrdinal
import CSLibExt.Logics.FirstOrder.Completeness

/-!
# Transitive sets of ordinals in first-order ZF

To prove the characterization by completeness, work in an arbitrary model of ZF.
Two ordinals are comparable because their intersection is an initial segment of each:
if it is proper, it is the least member omitted from the intersection.

## References

* [T. Button, *Set Theory: An Open Introduction* (Fall 2021, §10.6,
  pp. 140–142)][button2021settheory].
-/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]
local notation "Ordₛ(" x ")" => isVonNeumannOrdinal.Realize ![x]

variable {M : Type*} [Language.graph.Structure M] {a b : M}

-- An ordinal contains only ordinals: restrict its well-order to a member.
private theorem ordinalMember (ha : Ordₛ(a)) (hb : b ∈ₛ a) : Ordₛ(b) := by
  rw [realize_isVonNeumannOrdinal] at ha ⊢
  obtain ⟨hsub, hirr, htrans, hcmp, hleast⟩ := ha
  have hba := hsub b hb
  exact ⟨fun y hy z hz ↦ htrans z y b (hsub y (hba y hy) z hz) (hba y hy) hb hz hy,
    fun y hy ↦ hirr y (hba y hy),
    fun y z w hy hz hw ↦ htrans y z w (hba y hy) (hba z hz) (hba w hw),
    fun y z hy hz ↦ hcmp y z (hba y hy) (hba z hz),
    fun s hs ↦ hleast s fun t ht ↦ hba t (hs t ht)⟩

-- Take the first member satisfying a formula with parameter `b`, or `a` if none does.
-- In both cases no member of the result satisfies the formula.
private theorem ordinalBoundary (hM : M ⊨ ZFTheory) (ha : Ordₛ(a)) (b : M)
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin 1)) (hφ : ∀ i : Fin 1, Sum.inl i ∈ φ.freeVarFinset) :
    ∃ c : M, ((c ∈ₛ a ∧ φ.Realize (Sum.elim ![b] ![c])) ∨ c = a) ∧
      ∀ t : M, t ∈ₛ c → ¬ φ.Realize (Sum.elim ![b] ![t]) := by
  rw [realize_isVonNeumannOrdinal] at ha
  obtain ⟨hsub, hirr, htrans, _, hleast⟩ := ha
  obtain ⟨d, hd⟩ := (model_zfTheory_iff.mp hM).2.2.2.2.2.2.1 1 φ hφ ![b] a
  by_cases h : ∃ t : M, t ∈ₛ d
  · obtain ⟨c, hc, hmin⟩ := hleast d (fun t ht ↦ ((hd t).mp ht).1) h
    have hca := ((hd c).mp hc).1
    refine ⟨c, Or.inl ((hd c).mp hc), fun t ht hφt ↦ ?_⟩
    have hta := hsub c hca t ht
    rcases hmin t ((hd t).mpr ⟨hta, hφt⟩) with hct | rfl
    · exact hirr c hca (htrans c t c hca hta hca hct ht)
    · exact hirr _ hca ht
  · exact ⟨a, Or.inr rfl, fun t ht hφt ↦ h ⟨t, (hd t).mpr ⟨ht, hφt⟩⟩⟩

-- The intersection is `a` or the least member of `a` outside `b`.
private theorem ordinalCut (hM : M ⊨ ZFTheory) (ha : Ordₛ(a)) (hb : Ordₛ(b)) :
    ∃ c : M, (c ∈ₛ a ∨ c = a) ∧ ∀ t : M, t ∈ₛ c ↔ t ∈ₛ a ∧ t ∈ₛ b := by
  obtain ⟨c, hc, hbelow⟩ := ordinalBoundary hM ha b
    (Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))).not
    (by intro i; rw [Subsingleton.elim i 0]; decide)
  simp only [Formula.realize_not, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, not_not] at hc hbelow
  rw [realize_isVonNeumannOrdinal] at ha hb
  rcases hc with ⟨hca, hcb⟩ | rfl
  · refine ⟨c, Or.inl hca, fun t ↦ ⟨fun ht ↦ ⟨ha.1 c hca t ht, hbelow t ht⟩, ?_⟩⟩
    rintro ⟨hta, htb⟩
    rcases ha.2.2.2.1 t c hta hca with htc | rfl | hct
    · exact htc
    · exact (hcb htb).elim
    · exact (hcb (hb.1 t htb c hct)).elim
  · exact ⟨_, Or.inr rfl, fun t ↦ ⟨fun ht ↦ ⟨ht, hbelow t ht⟩, And.left⟩⟩

private theorem ordinalTrichotomy (hM : M ⊨ ZFTheory) (ha : Ordₛ(a)) (hb : Ordₛ(b)) :
    a ∈ₛ b ∨ a = b ∨ b ∈ₛ a := by
  obtain ⟨c, hca, hc⟩ := ordinalCut hM ha hb
  obtain ⟨d, hdb, hd⟩ := ordinalCut hM hb ha
  have heq := (model_zfTheory_iff.mp hM).1 c d fun t ↦
    (hc t).trans (and_comm.trans (hd t).symm)
  subst d
  rcases hca with hca | rfl <;> rcases hdb with hcb | rfl
  · exact (((realize_isVonNeumannOrdinal _).mp ha).2.1 c hca
      ((hc c).mpr ⟨hca, hcb⟩)).elim
  · exact Or.inr (Or.inr hca)
  · exact Or.inl hcb
  · exact Or.inr (Or.inl rfl)

-- In a nonempty set `s` of ordinals, either the chosen `a ∈ s` is minimal, or the least
-- member of `a ∩ s` is minimal in `s`. The intersection exists by Separation.
private theorem minimalOrdinal (hM : M ⊨ ZFTheory) {s : M} (ha : Ordₛ(a)) (has : a ∈ₛ s) :
    ∃ m : M, m ∈ₛ s ∧ ∀ t : M, t ∈ₛ s → ¬ t ∈ₛ m := by
  obtain ⟨m, hm, hbelow⟩ := ordinalBoundary hM ha s
    (Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
    (by intro i; rw [Subsingleton.elim i 0]; decide)
  simp only [Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero] at hm hbelow
  refine ⟨m, ?_, fun t hts htm ↦ hbelow t htm hts⟩
  exact hm.elim And.right fun h ↦ h.symm ▸ has

local notation:50 i:51 " ∈ₒ " j:51 =>
  Language.adj.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))
local notation "Ordₒ(" i ")" =>
  BoundedFormula.relabel (fun _ ↦ Sum.inr i) isVonNeumannOrdinal

-- Relabel the sole free variable of the ordinal formula to the indicated bound level.
private theorem realize_ordinalAt {n : ℕ} (i : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (Ordₒ(i)).Realize v xs ↔ Ordₛ(xs i) := by
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  apply iff_of_eq
  apply congrArg isVonNeumannOrdinal.Realize
  funext j
  rw [Subsingleton.elim j 0]
  rfl

/-- **Characterization of von Neumann ordinals in ZF.** In the first-order language with
membership and equality, Zermelo–Fraenkel set theory proves the following sentence. For every
set `A`, `A` is a von Neumann ordinal if and only if `A` is transitive (each member is a
subset of `A`) and all its members are von Neumann ordinals. Here an ordinal is a transitive set
well-ordered by membership, and provability is natural deduction from `ZFTheory`.

Source: [T. Button, *Set Theory: An Open Introduction*, Open Logic Project (Fall 2021,
Definition 10.13, p. 139; §10.6, Corollary 10.19, p. 142)][button2021settheory]. -/
public theorem zfTheory_provable_ordinal_iff_transitive_and_forall_mem_ordinal :
    Provable (α := ℕ) (Formula.relabel Empty.elim '' ZFTheory)
      (Formula.relabel Empty.elim
        ((Ordₒ(0)).iff
          (((1 ∈ₒ 0).imp
            ((2 ∈ₒ 1).imp (2 ∈ₒ 0) : Language.graph.BoundedFormula Empty 3).all).all ⊓
            ((1 ∈ₒ 0).imp Ordₒ(1)).all)).all) := by
  refine provable_iff_models.mpr fun N v xs ↦ ?_
  rw [Subsingleton.elim xs default]
  change Formula.Realize _ v
  rw [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) default]
  rw [Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, realize_ordinalAt,
    Subsingleton.elim (default : Fin 0 → N) ![], Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  intro x
  constructor
  · intro hx
    exact ⟨((realize_isVonNeumannOrdinal _).mp hx).1, fun _ hy ↦ ordinalMember hx hy⟩
  · rintro ⟨hsub, hord⟩
    have hM : N ⊨ ZFTheory := inferInstance
    have hcmp := fun y z hy hz ↦ ordinalTrichotomy hM (hord y hy) (hord z hz)
    rw [realize_isVonNeumannOrdinal]
    refine ⟨hsub, ?_, ?_, hcmp, ?_⟩
    · intro y hy hyy
      exact ((realize_isVonNeumannOrdinal _).mp (hord y hy)).2.1 y hyy hyy
    · intro y z w _ _ hw hyz hzw
      exact ((realize_isVonNeumannOrdinal _).mp (hord w hw)).1 z hzw y hyz
    · rintro s hs ⟨a, ha⟩
      obtain ⟨m, hm, hmin⟩ := minimalOrdinal hM (hord a (hs a ha)) ha
      refine ⟨m, hm, fun t ht ↦ ?_⟩
      rcases hcmp m t (hs m hm) (hs t ht) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hmin t ht h).elim

end Cslib.Logic.FOL
