/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Definable.Monotone
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Definable.Symbols

/-!
# Immerman-Vardi: closure properties of FO + LFP definable queries

Definable queries (`IsDef`) contain equality, the order and the edge relation, and are closed
under the Boolean connectives, quantifiers, finite disjunctions and conjunctions, and
substitution of variables. Positive bodies (`IsDefR`) contain the atoms of their relation and the
definable queries that do not read it, and are closed under conjunction, disjunction and
quantifiers. The least fixed point of a positive body is definable (`isDef_lfp`): the bounded
iteration `ogEval` performs reaches the least fixed point of a monotone operator.

Every least-fixed-point operator these constructions add binds a symbol above all symbols of the
formula it wraps, so it never captures a free atom (read as the empty relation). Substitution of
variables wraps a formula in such an operator, applied to the substituted variables: the body
ignores the recursive relation, so every stage of the iteration (there is at least one) evaluates
it at those variables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open FOLFP Function

variable {k m : ℕ}

theorem IsDef.congr {P Q : Query k} (hP : IsDef k P)
    (h : ∀ G : OrderedGraph, 0 < G.1 → ∀ v, P G v ↔ Q G v) : IsDef k Q := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  exact ⟨ψ, hwf, hall, fun G hn ρ => (hsem G hn ρ).trans (h G hn _)⟩

theorem isDef_true (k : ℕ) : IsDef k fun _ _ => True := by
  exact ⟨.eq 0 0, trivial, trivial, fun G _ ρ => by simp only [ogEval]⟩

theorem isDef_false (k : ℕ) : IsDef k fun _ _ => False := by
  exact ⟨.not (.eq 0 0), trivial, trivial, fun G _ ρ => by
    simp only [ogEval, not_true_eq_false]⟩

theorem isDef_eq (i j : Fin k) : IsDef k fun _ v => v i = v j := by
  exact ⟨.eq i j, trivial, trivial, fun G _ ρ => by simp only [ogEval]⟩

theorem isDef_lt (i j : Fin k) : IsDef k fun _ v => v i < v j := by
  exact ⟨.rel 0 [i, j], by simp [OGWellFormed], trivial, fun G _ ρ => by
    simp only [ogEval, List.map_cons, List.map_nil, ogBase, Fin.lt_def]⟩

theorem isDef_edge (i j : Fin k) : IsDef k fun G v => ogEdge G (v i) (v j) := by
  exact ⟨.rel 1 [i, j], by simp [OGWellFormed], trivial, fun G _ ρ => by
    simp only [ogEval, List.map_cons, List.map_nil, ogBase]⟩

theorem IsDef.not {P : Query k} (hP : IsDef k P) : IsDef k fun G v => ¬ P G v := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  exact ⟨.not ψ, hwf, hall, fun G hn ρ => by simp only [ogEval, hsem G hn ρ]⟩

theorem IsDef.and {P Q : Query k} (hP : IsDef k P) (hQ : IsDef k Q) :
    IsDef k fun G v => P G v ∧ Q G v := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  obtain ⟨χ, hwf', hall', hsem'⟩ := hQ
  exact ⟨.and ψ χ, ⟨hwf, hwf'⟩, ⟨hall, hall'⟩, fun G hn ρ => by
    simp only [ogEval, hsem G hn ρ, hsem' G hn ρ]⟩

theorem IsDef.or {P Q : Query k} (hP : IsDef k P) (hQ : IsDef k Q) :
    IsDef k fun G v => P G v ∨ Q G v := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  obtain ⟨χ, hwf', hall', hsem'⟩ := hQ
  exact ⟨.or ψ χ, ⟨hwf, hwf'⟩, ⟨hall, hall'⟩, fun G hn ρ => by
    simp only [ogEval, hsem G hn ρ, hsem' G hn ρ]⟩

theorem IsDef.imp {P Q : Query k} (hP : IsDef k P) (hQ : IsDef k Q) :
    IsDef k fun G v => P G v → Q G v := by
  exact (hP.not.or hQ).congr fun _ _ _ => imp_iff_not_or.symm

theorem IsDef.iff {P Q : Query k} (hP : IsDef k P) (hQ : IsDef k Q) :
    IsDef k fun G v => (P G v ↔ Q G v) := by
  exact ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ _ => iff_iff_implies_and_implies.symm

theorem IsDef.exists {P : Query (k + 1)} (hP : IsDef (k + 1) P) :
    IsDef k fun G v => ∃ a, P G (Fin.cons a v) := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  refine ⟨.exists ψ, hwf, hall, fun G hn ρ => ?_⟩
  simp only [ogEval]
  refine exists_congr fun a => ?_
  rw [hsem G hn]
  congr! 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem IsDef.forall {P : Query (k + 1)} (hP : IsDef (k + 1) P) :
    IsDef k fun G v => ∀ a, P G (Fin.cons a v) := by
  exact hP.not.exists.not.congr fun _ _ _ => not_exists_not

theorem IsDef.comp {P : Query m} (hP : IsDef m P) (σ : Fin m → Fin k) :
    IsDef k fun G v => P G (v ∘ σ) := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  -- wrap `ψ` in a least-fixed-point operator binding a fresh symbol, applied to `σ`
  have hR : symBound ψ ≤ max 2 (symBound ψ) := le_max_right _ _
  refine ⟨.lfp (max 2 (symBound ψ)) m ψ (List.ofFn fun i => (σ i : ℕ)),
    ⟨le_max_left _ _, List.length_ofFn, (wellFormed_congr ψ fun i hi => ?_).2 hwf⟩,
    ⟨le_max_left _ _, (positiveIn_and_negativeIn_of_symBound_le ψ hR).1, hall⟩,
    fun G hn ρ => ?_⟩
  · exact update_of_ne (by omega) _ _
  · rw [ogEval_lfp_of_symBound_le hn ρ _ hR, hsem G hn]
    congr! 1
    funext i
    simp

theorem isDef_const (k : ℕ) (p : Prop) : IsDef k fun _ _ => p := by
  by_cases hp : p
  · exact (isDef_true k).congr fun _ _ _ => by simp [hp]
  · exact (isDef_false k).congr fun _ _ _ => by simp [hp]

theorem isDef_list_or {ι : Type*} (l : List ι) {P : ι → Query k}
    (hP : ∀ i ∈ l, IsDef k (P i)) : IsDef k fun G v => ∃ i ∈ l, P i G v := by
  induction l with
  | nil => exact (isDef_false k).congr fun _ _ _ => by simp
  | cons a l ih =>
    exact ((hP a (by simp)).or (ih fun i hi => hP i (by simp [hi]))).congr fun _ _ _ => by simp

theorem isDef_list_and {ι : Type*} (l : List ι) {P : ι → Query k}
    (hP : ∀ i ∈ l, IsDef k (P i)) : IsDef k fun G v => ∀ i ∈ l, P i G v := by
  induction l with
  | nil => exact (isDef_true k).congr fun _ _ _ => by simp
  | cons a l ih =>
    exact ((hP a (by simp)).and (ih fun i hi => hP i (by simp [hi]))).congr fun _ _ _ => by simp

theorem isDef_fintype_or {ι : Type*} [Finite ι] {P : ι → Query k}
    (hP : ∀ i, IsDef k (P i)) : IsDef k fun G v => ∃ i, P i G v := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact (isDef_list_or l fun i _ => hP i).congr fun _ _ _ => by simp [hl]

theorem isDef_fintype_and {ι : Type*} [Finite ι] {P : ι → Query k}
    (hP : ∀ i, IsDef k (P i)) : IsDef k fun G v => ∀ i, P i G v := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact (isDef_list_and l fun i _ => hP i).congr fun _ _ _ => by simp [hl]

theorem IsDefR.congr {B C : RQuery m k} (hB : IsDefR m k B)
    (h : ∀ G : OrderedGraph, 0 < G.1 → ∀ X v, B G X v ↔ C G X v) : IsDefR m k C := by
  obtain ⟨N, hN⟩ := hB
  refine ⟨N, fun R hR => ?_⟩
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN R hR
  exact ⟨ψ, hwf, hall, hpos, fun G hn ρ X => (hsem G hn ρ X).trans (h G hn _ _)⟩

theorem IsDefR.lift {P : Query k} (hP : IsDef k P) : IsDefR m k fun G _ v => P G v := by
  obtain ⟨ψ, hwf, hall, hsem⟩ := hP
  -- every symbol at or above the symbol bound of `ψ` is fresh for it
  refine ⟨symBound ψ, fun R hR => ⟨ψ, (wellFormed_congr ψ fun i hi => ?_).2 hwf, hall,
    (positiveIn_and_negativeIn_of_symBound_le ψ hR).1, fun G hn ρ X => ?_⟩⟩
  · exact update_of_ne (by omega) _ _
  · rw [ogEval_congr ψ (fun i hi => update_of_ne (by omega) _ _), hsem G hn]

theorem IsDefR.atom (σ : Fin m → Fin k) : IsDefR m k fun _ X v => X (v ∘ σ) := by
  exact ⟨0, fun R _ => ⟨.rel R (List.ofFn fun i => (σ i : ℕ)), by simp [OGWellFormed],
    trivial, trivial, fun G _ ρ X => by simp [ogEval, List.map_ofFn, Function.comp_def]⟩⟩

theorem IsDefR.and {B C : RQuery m k} (hB : IsDefR m k B) (hC : IsDefR m k C) :
    IsDefR m k fun G X v => B G X v ∧ C G X v := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨N', hN'⟩ := hC
  refine ⟨max N N', fun R hR => ?_⟩
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN R (le_of_max_le_left hR)
  obtain ⟨χ, hwf', hall', hpos', hsem'⟩ := hN' R (le_of_max_le_right hR)
  exact ⟨.and ψ χ, ⟨hwf, hwf'⟩, ⟨hall, hall'⟩, ⟨hpos, hpos'⟩, fun G hn ρ X => by
    simp only [ogEval, hsem G hn ρ X, hsem' G hn ρ X]⟩

theorem IsDefR.or {B C : RQuery m k} (hB : IsDefR m k B) (hC : IsDefR m k C) :
    IsDefR m k fun G X v => B G X v ∨ C G X v := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨N', hN'⟩ := hC
  refine ⟨max N N', fun R hR => ?_⟩
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN R (le_of_max_le_left hR)
  obtain ⟨χ, hwf', hall', hpos', hsem'⟩ := hN' R (le_of_max_le_right hR)
  exact ⟨.or ψ χ, ⟨hwf, hwf'⟩, ⟨hall, hall'⟩, ⟨hpos, hpos'⟩, fun G hn ρ X => by
    simp only [ogEval, hsem G hn ρ X, hsem' G hn ρ X]⟩

theorem IsDefR.exists {B : RQuery m (k + 1)} (hB : IsDefR m (k + 1) B) :
    IsDefR m k fun G X v => ∃ a, B G X (Fin.cons a v) := by
  obtain ⟨N, hN⟩ := hB
  refine ⟨N, fun R hR => ?_⟩
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN R hR
  refine ⟨.exists ψ, hwf, hall, hpos, fun G hn ρ X => ?_⟩
  simp only [ogEval]
  refine exists_congr fun a => ?_
  rw [hsem G hn]
  congr! 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem IsDefR.forall {B : RQuery m (k + 1)} (hB : IsDefR m (k + 1) B) :
    IsDefR m k fun G X v => ∀ a, B G X (Fin.cons a v) := by
  obtain ⟨N, hN⟩ := hB
  refine ⟨N, fun R hR => ?_⟩
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN R hR
  refine ⟨.not (.exists (.not ψ)), hwf, hall, hpos, fun G hn ρ X => ?_⟩
  simp only [ogEval, not_exists, not_not]
  refine forall_congr' fun a => ?_
  rw [hsem G hn]
  congr! 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem isDefR_list_or {ι : Type*} (l : List ι) {B : ι → RQuery m k}
    (hB : ∀ i ∈ l, IsDefR m k (B i)) : IsDefR m k fun G X v => ∃ i ∈ l, B i G X v := by
  induction l with
  | nil => exact (IsDefR.lift (isDef_false k)).congr fun _ _ _ _ => by simp
  | cons a l ih =>
    exact ((hB a (by simp)).or (ih fun i hi => hB i (by simp [hi]))).congr fun _ _ _ _ => by simp

theorem isDefR_list_and {ι : Type*} (l : List ι) {B : ι → RQuery m k}
    (hB : ∀ i ∈ l, IsDefR m k (B i)) : IsDefR m k fun G X v => ∀ i ∈ l, B i G X v := by
  induction l with
  | nil => exact (IsDefR.lift (isDef_true k)).congr fun _ _ _ _ => by simp
  | cons a l ih =>
    exact ((hB a (by simp)).and (ih fun i hi => hB i (by simp [hi]))).congr fun _ _ _ _ => by
      simp

theorem isDefR_fintype_or {ι : Type*} [Finite ι] {B : ι → RQuery m k}
    (hB : ∀ i, IsDefR m k (B i)) : IsDefR m k fun G X v => ∃ i, B i G X v := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact (isDefR_list_or l fun i _ => hB i).congr fun _ _ _ _ => by simp [hl]

theorem isDefR_fintype_and {ι : Type*} [Finite ι] {B : ι → RQuery m k}
    (hB : ∀ i, IsDefR m k (B i)) : IsDefR m k fun G X v => ∀ i, B i G X v := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact (isDefR_list_and l fun i _ => hB i).congr fun _ _ _ _ => by simp [hl]

-- The least fixed point of a positive body: `v` lies in every relation `X` closed under `B`.
theorem isDef_lfp {B : RQuery m m} (hB : IsDefR m m B) :
    IsDef m fun G v => ∀ X : (Fin m → Fin G.1) → Prop, (∀ w, B G X w → X w) → X v := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨ψ, hwf, hall, hpos, hsem⟩ := hN (max N 2) (le_max_left _ _)
  refine ⟨.lfp (max N 2) m ψ (List.ofFn fun i : Fin m => (i : ℕ)),
    ⟨le_max_right _ _, List.length_ofFn, hwf⟩, ⟨le_max_right _ _, hpos, hall⟩, fun G hn ρ => ?_⟩
  -- the body is monotone in the relation
  have hmono : ∀ X X' : (Fin m → Fin G.1) → Prop, (∀ w, X w → X' w) →
      ∀ w, B G X w → B G X' w := by
    intro X X' hX w hw
    let ρw : ℕ → Fin G.1 := fun j => if h : j < m then w ⟨j, h⟩ else ⟨0, hn⟩
    have hρw : (fun i : Fin m => ρw i) = w := funext fun i => by simp [ρw, i.isLt]
    let lift : ((Fin m → Fin G.1) → Prop) → List (Fin G.1) → Prop :=
      fun Y l => ∃ u, List.ofFn u = l ∧ Y u
    have hlift : ∀ Y, (fun u => lift Y (List.ofFn u)) = Y := fun Y => funext fun u =>
      propext ⟨fun ⟨u', hu, hY⟩ => List.ofFn_injective hu ▸ hY, fun hY => ⟨u, rfl, hY⟩⟩
    have h1 := hsem G hn ρw (lift X)
    have h2 := hsem G hn ρw (lift X')
    rw [hlift, hρw] at h1 h2
    refine h2.1 ((ogEval_mono ψ hall (max N 2) ρw _ _ (fun i hi => ?_) ?_).1 hpos (h1.2 hw))
    · simp [update_of_ne hi]
    · simp only [update_self]
      exact fun l ⟨u, hu, hXu⟩ => ⟨u, hu, hX u hXu⟩
  -- the iterates, read on tuples, follow the body from the empty relation
  have key := iterate_finite_iff_lfp hmono
    (Y := fun t w => ogEval.ogLFPIter G ρ (ogBase G fun _ _ => False) (max N 2) m ψ t
      (List.ofFn w))
    (fun w => by simp only [ogEval.ogLFPIter, not_false_eq_true])
    (fun t w => by
      simp only [ogEval.ogLFPIter]
      rw [hsem G hn]
      congr! 1
      funext i
      simp)
    (N := G.1 ^ m) (by simp) (fun i => ρ i)
  simp only [ogEval, List.map_ofFn]
  exact key

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
