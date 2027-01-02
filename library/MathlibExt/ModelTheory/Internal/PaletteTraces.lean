/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.ModelTheory.Complexity
public import MathlibExt.ModelTheory.GroupLanguage
public import MathlibExt.ModelTheory.Internal.SyllableWidth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.ModelTheory.Internal.MarkerSubstitution

/-! # Free groups with a finite palette of syllable exponents

A palette `u : ι → C` gives values to finitely many names of exponents, a pattern is a word whose
exponents are such names (`Pattern`, `ev`), and an element is covered by `u` if it is the value at
`u` of a pattern that is a reduced word there (`Covers`). A formula has finite traces (`Trace`) if,
for every finite `ι`, the palettes fall into finitely many classes such that two palettes of one
class make the formula hold at the same tuples of patterns that are reduced at them. Finite traces
pass through a universal quantifier (`trace_all`) as soon as counterexamples can be chosen with
boundedly many new exponents whenever the parameters and the other variables are covered by the
palette (`Short`). This holds for universal formulas when `r ≥ 1` (`short_universal`), and for
existential formulas with finitely many parameters when `r ≥ 2` (`short_existential`).

The proof of `short_existential` follows that of Merzlyakov's theorem on positive formulas in
O. Kharlampovich and A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
(2005), Section 4.4, [arXiv:math/0312509v2](https://arxiv.org/abs/math/0312509v2).
-/

@[expose] public section

namespace Palette.Internal
open FirstOrder Language Merz
attribute [local instance] groupLanguageStructure

/-- A bounded number of products controls the value of a term. -/
private lemma term_transfer {F G : Type} [Group F] [Group G] {β : Type} (t : groupLanguage.Term β) :
    ∃ M : ℕ, ∀ v : β → F, ∃ S : List (F × F), S.length ≤ M ∧
      ∀ L : F → G, L 1 = 1 → (∀ p ∈ S, Resp L p) → t.realize (L ∘ v) = L (t.realize v) := by
  induction t with
  | var q => exact ⟨0, fun v => ⟨[], by simp, fun L _ _ => rfl⟩⟩
  | func fn ts ih =>
    cases fn with
    | one => exact ⟨0, fun v => ⟨[], by simp, fun L h1 _ => h1.symm⟩⟩
    | inv =>
      obtain ⟨M, h⟩ := ih 0
      refine ⟨M + 1, fun v => ?_⟩
      obtain ⟨S, hS, h⟩ := h v
      let x := (ts 0).realize v
      refine ⟨(x, x⁻¹) :: S, by simpa using hS, fun L h1 hL => ?_⟩
      have e := h L h1 fun p hp => hL p (by simp [hp])
      have e2 : L (x * x⁻¹) = L x * L x⁻¹ := hL (x, x⁻¹) (by simp)
      rw [mul_inv_cancel, h1] at e2
      change ((ts 0).realize (L ∘ v))⁻¹ = L x⁻¹
      rw [e]
      exact inv_eq_of_mul_eq_one_right e2.symm
    | mul =>
      obtain ⟨M₁, h₁⟩ := ih 0
      obtain ⟨M₂, h₂⟩ := ih 1
      refine ⟨M₁ + M₂ + 1, fun v => ?_⟩
      obtain ⟨S₁, hS₁, h₁⟩ := h₁ v
      obtain ⟨S₂, hS₂, h₂⟩ := h₂ v
      let x := (ts 0).realize v
      let y := (ts 1).realize v
      refine ⟨(x, y) :: (S₁ ++ S₂), by simp; omega, fun L h1 hL => ?_⟩
      have e₁ := h₁ L h1 fun p hp => hL p (by simp [hp])
      have e₂ := h₂ L h1 fun p hp => hL p (by simp [hp])
      have e : L (x * y) = L x * L y := hL (x, y) (by simp)
      change (ts 0).realize (L ∘ v) * (ts 1).realize (L ∘ v) = L (x * y)
      rw [e₁, e₂, e]

/-- Words whose exponents are names in `ι`: lists of pairs of a generator and a name. -/
abbrev Pattern (r : ℕ) (ι : Type) := List (Fin r × ι)

variable {r n : ℕ} {ι β : Type}

/-- The syllables of a pattern when its names take the values `u`. -/
def label (u : ι → C) (l : Pattern r ι) : List (Σ _ : Fin r, C) :=
  l.map fun p => ⟨p.1, u p.2⟩

/-- The element of `F r` given by a pattern when its names take the values `u`. -/
def ev (u : ι → C) (l : Pattern r ι) : F r :=
  pr (fun i x => FreeGroup.of i ^ (ex x).toAdd) (label u l)

/-- The exponents of `x` lie in the palette `u`: `x` is the value at `u` of a pattern that is a
reduced word there. -/
def Covers (u : ι → C) (x : F r) : Prop :=
  ∃ l : Pattern r ι, Val (label u l) ∧ ev u l = x

/-- A counterexample can be chosen with boundedly many new syllable values.
The bound is uniform in the lengths of the parameters and in their exponent values. -/
def Short (r : ℕ) (φ : groupLanguage.BoundedFormula β (n + 1)) : Prop :=
  ∀ (ι : Type) [Finite ι], ∃ k : ℕ, ∀ (u : ι → C) (p : β → F r) (v : Fin n → F r),
    (∀ i, Covers u (p i)) → (∀ i, Covers u (v i)) → ¬ φ.all.Realize p v →
    ∃ (y : F r) (z : Fin k → C), Covers (Sum.elim u z) y ∧ ¬ φ.Realize p (Fin.snoc v y)

/-- Varying the exponent values on a fixed finite alphabet gives only finitely many
truth functions of the underlying word patterns. -/
def Trace (r : ℕ) (φ : groupLanguage.BoundedFormula β n) : Prop :=
  ∀ (ι : Type) [Finite ι], ∃ (D : Type) (_ : Finite D) (c : (ι → C) → D),
    ∀ (u u' : ι → C), c u = c u' → ∀ (p : β → Pattern r ι) (v : Fin n → Pattern r ι),
      (∀ i, Val (label u (p i))) → (∀ i, Val (label u (v i))) →
      (φ.Realize (ev u ∘ p) (ev u ∘ v) → φ.Realize (ev u' ∘ p) (ev u' ∘ v)) ∧
      (∀ i, Val (label u' (p i))) ∧ (∀ i, Val (label u' (v i)))

lemma val_label {u u' : ι → C} (hz : ∀ i, u i = 1 ↔ u' i = 1) (l : Pattern r ι)
    (h : Val (label u l)) : Val (label u' l) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact mt (hz p.2).mpr (h.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · simpa only [label, List.isChain_map] using h.2

/-- A pattern, read over `k` more names. -/
def extend {k : ℕ} (l : Pattern r ι) : Pattern r (ι ⊕ Fin k) :=
  l.map fun p => (p.1, .inl p.2)

@[simp] lemma label_extend {k : ℕ} (u : ι → C) (z : Fin k → C) (l : Pattern r ι) :
    label (Sum.elim u z) (extend l) = label u l := by simp [label, extend, Function.comp_def]

@[simp] lemma ev_extend {k : ℕ} (u : ι → C) (z : Fin k → C) (l : Pattern r ι) :
    ev (Sum.elim u z) (extend l) = ev u l := by simp [ev]

private lemma exteq {k : ℕ} (u : ι → C) (z : Fin k → C) (p : β → Pattern r ι) :
    ev (Sum.elim u z) ∘ extend ∘ p = ev u ∘ p := by funext; simp

/-- Finite traces pass from `φ` to `∀ y, φ` when `φ` has short counterexamples. -/
theorem trace_all {φ : groupLanguage.BoundedFormula β (n + 1)}
    (h : Trace r φ) (hs : Short r φ) : Trace r φ.all := by
  classical
  intro ι _
  obtain ⟨k, hk⟩ := hs ι
  obtain ⟨D, hD, c, hc⟩ := h (ι ⊕ Fin k)
  refine ⟨(ι → Prop) × Set D, inferInstance, fun u => (fun i => u i = 1,
    Set.range fun z : Fin k → C => c (Sum.elim u z)), ?_⟩
  intro u u' he p v hp hv
  have hz : ∀ i, u i = 1 ↔ u' i = 1 := fun i => iff_of_eq (congrFun (congrArg Prod.fst he) i)
  have hp' := fun i => val_label hz _ (hp i)
  have hv' := fun i => val_label hz _ (hv i)
  refine ⟨?_, hp', hv'⟩
  intro ht
  by_contra hn
  obtain ⟨y, z', ⟨l, hl, rfl⟩, hy⟩ := hk u' _ _ (fun i => ⟨p i, hp' i, rfl⟩)
    (fun i => ⟨v i, hv' i, rfl⟩) hn
  obtain ⟨z, hez⟩ : ∃ z : Fin k → C, c (Sum.elim u' z') = c (Sum.elim u z) := by
    have he' : Set.range (fun z : Fin k → C => c (Sum.elim u z)) =
        Set.range (fun z : Fin k → C => c (Sum.elim u' z)) := congrArg Prod.snd he
    obtain ⟨z, eq⟩ := he'.symm.subset (Set.mem_range_self (f := fun z => c (Sum.elim u' z)) z')
    exact ⟨z, eq.symm⟩
  let t : Fin (n + 1) → Pattern r (ι ⊕ Fin k) := Fin.snoc (extend ∘ v) l
  have hpt : ∀ i, Val (label (Sum.elim u' z') ((extend ∘ p) i)) := by simpa using hp'
  have hvt : ∀ i, Val (label (Sum.elim u' z') (t i)) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [t] using hl
    · simpa [t] using hv' j
  obtain ⟨_, hpz, hvz⟩ := hc _ _ hez _ _ hpt hvt
  have hh := (hc _ _ hez.symm _ _ hpz hvz).1
  unfold t at hh
  rw [Fin.comp_snoc, Fin.comp_snoc, exteq, exteq, exteq, exteq] at hh
  exact hy (hh (BoundedFormula.realize_all.mp ht _))

private abbrev Diagram (ι : Type) := (ι → ι → Prop) × (ι → ι → Prop) × (ι → ι → ι → Prop)

private def diag (u : ι → C) : Diagram ι :=
  (fun i j => u i = u j, fun i j => u i = (u j)⁻¹, fun i j k => u i * u j = u k)

/-- Values with the same coincidences and inverse pairs correspond under a map respecting inverses
and fixing all other values. -/
lemma exists_relabel {G I : Type} [Group G] {a b : I → G} (he : ∀ i j, a i = a j → b i = b j)
    (hi : ∀ i j, a i = (a j)⁻¹ → b i = (b j)⁻¹) :
    ∃ f : G → G, (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ i, f (a i) = b i) ∧
      ∀ x, (∀ i, x ≠ a i ∧ x ≠ (a i)⁻¹) → f x = x := by
  classical
  let R : G → G → Prop := fun x y => ∃ i, (x = a i ∧ y = b i) ∨ (x = (a i)⁻¹ ∧ y = (b i)⁻¹)
  have funR : ∀ x y z, R x y → R x z → y = z := by
    rintro x y z ⟨i, (⟨h₁, rfl⟩ | ⟨h₁, rfl⟩)⟩ ⟨j, (⟨h₂, rfl⟩ | ⟨h₂, rfl⟩)⟩
    · exact he i j (h₁.symm.trans h₂)
    · exact hi i j (h₁.symm.trans h₂)
    · exact (hi j i (h₂.symm.trans h₁)).symm
    · exact congrArg Inv.inv (he i j (inv_inj.mp (h₁.symm.trans h₂)))
  have invR : ∀ x y, R x y → R x⁻¹ y⁻¹ := by
    rintro x y ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inl ⟨inv_inv _, inv_inv _⟩⟩
  let f := fun x => if hx : ∃ y, R x y then hx.choose else x
  have hf : ∀ x y, R x y → f x = y := by
    intro x y hxy
    have hx : ∃ z, R x z := ⟨y, hxy⟩
    exact (dite_eq_left hx).trans (funR x _ y hx.choose_spec hxy)
  refine ⟨f, fun x => ?_, fun i => hf _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩, fun x h => dite_eq_right ?_⟩
  · by_cases hx : ∃ y, R x y
    · obtain ⟨y, hxy⟩ := hx
      rw [hf _ _ hxy, hf _ _ (invR _ _ hxy)]
    · have hx' : ¬∃ y, R x⁻¹ y := by
        rintro ⟨y, hy⟩
        exact hx ⟨y⁻¹, by simpa using invR _ _ hy⟩
      simp only [f, dite_eq_right hx, dite_eq_right hx']
  · rintro ⟨y, i, hxy | hxy⟩
    · exact (h i).1 hxy.1
    · exact (h i).2 hxy.1

private lemma align {u v : ι → C} (h : diag u = diag v) :
    ∃ f : C → C, (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ i, f (u i) = v i) ∧
      ∀ i j k, u i * u j = u k → f (u i * u j) = f (u i) * f (u j) := by
  simp only [diag, Prod.mk.injEq] at h
  obtain ⟨f, hf, hu, -⟩ := exists_relabel
    (fun i j => (iff_of_eq (congrFun (congrFun h.1 i) j)).mp)
    (fun i j => (iff_of_eq (congrFun (congrFun h.2.1 i) j)).mp)
  refine ⟨f, hf, hu, fun i j k hk => ?_⟩
  rw [hk, hu, hu, hu]
  exact ((iff_of_eq (congrFun (congrFun (congrFun h.2.2 i) j) k)).mp hk).symm

/-- Replace each exponent `a` of `x` by `f a`. -/
noncomputable def sub (f : C → C) (x : F r) : F r :=
  pr (fun i a => FreeGroup.of i ^ (ex (f a)).toAdd) (syl (freeGroupEquivCoprodI x))

lemma sub_one (f : C → C) : sub f (1 : F r) = 1 := by
  unfold sub
  have : syl (1 : Monoid.CoprodI fun _ : Fin r => C) = [] := syl_one
  rw [map_one, this]; rfl

lemma syl_ev (u : ι → C) (l : Pattern r ι) (h : Val (label u l)) :
    syl (freeGroupEquivCoprodI (ev u l)) = label u l := word_eval h

private lemma sub_ev {u u' : ι → C} (l : Pattern r ι) (h : Val (label u l))
    (f : C → C) (hf : ∀ i, f (u i) = u' i) : sub f (ev u l) = ev u' l := by
  unfold sub
  rw [syl_ev _ _ h]
  simp [ev, label, pr, List.map_map, Function.comp_def, hf]

/-- Names for three exponents for each of `M` products. -/
abbrev More (M : ℕ) := Fin M × Fin 3

lemma products [Nonempty (Fin r)] {M : ℕ} (S : List (F r × F r)) (hS : S.length ≤ M) :
    ∃ a : More M → C, ∀ f : C → C, (∀ x, f x⁻¹ = (f x)⁻¹) →
      (∀ i j k, a i * a j = a k → f (a i * a j) = f (a i) * f (a j)) →
      ∀ p ∈ S, Resp (sub f) p := by
  let s := fun i : Fin M => S[i.val]?.getD (1,1)
  choose g m m' hg using fun i => syl_mul (freeGroupEquivCoprodI (s i).1)
    (freeGroupEquivCoprodI (s i).2)
  let a : More M → C := fun i => ![m i.1, m' i.1, m i.1 * m' i.1] i.2
  refine ⟨a, fun f hf ha p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  let i : Fin M := ⟨j, hj.trans_le hS⟩
  have hsi : s i = S[j] := by simp [s, i, hj]
  rw [← hsi]
  unfold Resp sub
  rw [map_mul]
  refine hg i (F r) (fun i x => FreeGroup.of i ^ (ex (f x)).toAdd) ?_ ?_
  · intro i x; simp [hf]
  · have hm : f (m i * m' i) = f (m i) * f (m' i) := ha (i,0) (i,1) (i,2) rfl
    simp [hm, zpow_add]

lemma trace_eq [Nonempty (Fin r)] (s t : groupLanguage.Term (β ⊕ Fin n)) :
    Trace r (s.bdEqual t) := by
  classical
  intro ι _
  obtain ⟨M, hM⟩ := term_transfer (F := F r) (G := F r) s
  obtain ⟨N, hN⟩ := term_transfer (F := F r) (G := F r) t
  let I := More (M + N)
  refine ⟨(ι → Prop) × Set (Diagram (ι ⊕ I)), inferInstance, fun u => (fun i => u i = 1,
    Set.range fun a : I → C => diag (Sum.elim u a)), ?_⟩
  intro u u' he p v hp hv
  have hz : ∀ i, u i = 1 ↔ u' i = 1 := fun i => iff_of_eq (congrFun (congrArg Prod.fst he) i)
  refine ⟨?_, fun i => val_label hz _ (hp i), fun i => val_label hz _ (hv i)⟩
  rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual]
  intro hx
  let w := Sum.elim (ev u ∘ p) (ev u ∘ v)
  obtain ⟨S, hS, hs⟩ := hM w
  obtain ⟨T, hT, ht⟩ := hN w
  obtain ⟨a, ha⟩ := products (M := M + N) (S ++ T) (by rw [List.length_append]; omega)
  have he' : Set.range (fun a : I → C => diag (Sum.elim u a)) =
      Set.range (fun a : I → C => diag (Sum.elim u' a)) := congrArg Prod.snd he
  obtain ⟨z, hz⟩ := he'.subset (Set.mem_range_self (f := fun a => diag (Sum.elim u a)) a)
  obtain ⟨f, hf, hu, hm⟩ := align hz.symm
  have hr := ha f hf fun i j k => hm (.inr i) (.inr j) (.inr k)
  have hu' : ∀ i, f (u i) = u' i := fun i => hu (.inl i)
  have hsub : sub f ∘ w = Sum.elim (ev u' ∘ p) (ev u' ∘ v) := by
    funext q
    rcases q with i | i
    · exact sub_ev _ (hp i) f hu'
    · exact sub_ev _ (hv i) f hu'
  rw [← hsub, hs _ (sub_one _) (fun q hq => hr q (List.mem_append_left _ hq)),
    ht _ (sub_one _) (fun q hq => hr q (List.mem_append_right _ hq))]
  exact congrArg _ hx

lemma cover_of_mem {u : ι → C} {x : F r}
    (h : ∀ p ∈ syl (freeGroupEquivCoprodI x), p.2 ∈ Set.range u) : Covers u x := by
  classical
  let s := syl (freeGroupEquivCoprodI x)
  choose g hg using fun p : {p // p ∈ s} => h p.val p.property
  let l : Pattern r ι := s.attach.map fun p => (p.val.1, g p)
  have he : label u l = s := by
    unfold label l
    rw [List.map_map]
    calc
      _ = s.attach.map Subtype.val := by
        refine List.map_congr_left fun p _ => ?_
        exact Sigma.ext rfl (heq_of_eq (hg p))
      _ = s := by simp
  refine ⟨l, by rw [he]; exact syl_val _, ?_⟩
  rw [ev, he]; exact syl_prod _

lemma common_palette [Finite β] (p : β → F r) :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → C), ∀ i, Covers u (p i) := by
  classical
  let s : β → List (Σ _ : Fin r, C) := fun i => syl (freeGroupEquivCoprodI (p i))
  let ι := Σ i, {x // x ∈ s i}
  have : ∀ i, Finite {x // x ∈ s i} := fun i => (s i).finite_toSet
  let u := fun a : ι => a.2.val.2
  exact ⟨ι, inferInstance, u, fun i => cover_of_mem (fun a ha => ⟨⟨i, a, ha⟩, rfl⟩)⟩

/-- The names in `ι` and three more. -/
abbrev Plus (ι : Type) := ι ⊕ Fin 3

/-- The palette `u` with the additional exponents `1`, `-1` and `-2 * (n + 1)`. -/
def pal (u : ι → C) (n : ℕ) : Plus ι → C :=
  Sum.elim u ![FreeGroup.of (), (FreeGroup.of ())⁻¹, (FreeGroup.of () ^ (2 * (n+1)))⁻¹]

/-- A pattern over `ι`, read over `Plus ι`. -/
def fixed (l : Pattern r ι) : Pattern r (Plus ι) := extend l

/-- The pattern whose value at `pal u n` is `(b * a * b * a⁻¹) ^ m * b ^ (-2 * (n + 1))`. -/
def test (a b : Fin r) : ℕ → Pattern r (Plus ι)
  | 0 => [(b, .inr 2)]
  | m + 1 => (b, .inr 0) :: (a, .inr 0) :: (b, .inr 0) :: (a, .inr 1) :: test a b m

lemma test_valid (u : ι → C) {a b : Fin r} (hab : a ≠ b) (m n : ℕ) :
    Val (label (pal u n) (test a b m)) := by
  have h1 : FreeGroup.of () ≠ (1 : C) := ne_one_of_ex (by rw [ex_u]; omega)
  have h2 : (FreeGroup.of () ^ (2*(n+1)))⁻¹ ≠ (1 : C) := ne_one_of_ex (by rw [ex_pow_inv]; omega)
  induction m with
  | zero => simp [Val, label, pal, test, h2]
  | succ m ih =>
    have hh : ∀ y ∈ (label (pal u n) (test a b m)).head?, y.1 = b := by
      cases m <;> simp [test, label]
    rw [test]
    change Val ([(⟨b, FreeGroup.of ()⟩ : Σ _ : Fin r, C), ⟨a, FreeGroup.of ()⟩,
      ⟨b, FreeGroup.of ()⟩, ⟨a, (FreeGroup.of ())⁻¹⟩] ++ label (pal u n) (test a b m))
    refine ⟨?_, List.isChain_append.mpr ⟨by simp [hab, hab.symm], ih.2, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> simp [h1]
      · exact ih.1 p h
    · intro x hx y hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      rw [← hx, hh y hy]; exact hab

private lemma test_eval (u : ι → C) (a b : Fin r) (m n : ℕ) :
    ev (pal u n) (test a b m) =
      (FreeGroup.of b * FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹) ^ m *
        (FreeGroup.of b ^ (2 * (n + 1)))⁻¹ := by
  induction m with
  | zero =>
    simp [ev, pal, label, test, pr, ex_u]
    norm_cast
  | succ m ih =>
    rw [test, pow_succ', mul_assoc, ← ih]
    simp [ev, label, pal, pr, ex_u, mul_assoc]

lemma test_comm (u : ι → C) {a b : Fin r} (hab : a ≠ b) (m n : ℕ) :
    ev (pal u n) (test a b (m+1)) ∈ commutator (F r) ↔ m = n := by
  rw [test_eval]
  constructor
  · intro h
    let f : F r →* Multiplicative ℤ := FreeGroup.lift fun i =>
      if i = b then Multiplicative.ofAdd 1 else 1
    have he : f _ = 1 := Group.Abelianization.commutator_le_ker f h
    have ht := congrArg Multiplicative.toAdd he
    simp [f, hab] at ht
    omega
  · rintro rfl
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, map_pow, pow_mul]
    rw [show ∀ x y : Group.Abelianization (F r), x * y * x * y⁻¹ = x ^ 2 by
      intro x y; rw [mul_right_comm x y x, mul_inv_cancel_right, pow_two], mul_inv_cancel]

/-- `f` respects inverses and sends only `1` to `1`. -/
def Regular (f : C → C) : Prop := (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ x, x = 1 ↔ f x = 1)

private lemma syllables_sub (f : C → C) (hf : Regular f) (x : F r) :
    syl (freeGroupEquivCoprodI (sub f x)) =
      (syl (freeGroupEquivCoprodI x)).map (fun p => ⟨p.1, f p.2⟩) := by
  obtain ⟨ι, hι, u, hu⟩ := common_palette (fun _ : Unit => x)
  obtain ⟨l, hl, rfl⟩ := hu ()
  rw [sub_ev (u' := f ∘ u) l hl f (fun _ => rfl),
    syl_ev _ _ (val_label (u' := f ∘ u) (fun i => hf.2 (u i)) l hl), syl_ev _ _ hl]
  simp [label, Function.comp_def]

lemma sub_ne (f : C → C) (hf : Regular f) {x : F r} (h : x ≠ 1) : sub f x ≠ 1 := by
  intro e
  have hs := syllables_sub f hf x
  have : syl (1 : Monoid.CoprodI fun _ : Fin r => C) = [] := syl_one
  rw [e, map_one, this, eq_comm, List.map_eq_nil_iff] at hs
  apply h
  conv_lhs => rw [← syl_prod x, hs]
  rfl

lemma sub_fixes {u : ι → C} {x : F r} (hx : Covers u x) {f : C → C} (hf : ∀ i, f (u i) = u i) :
    sub f x = x := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact sub_ev _ hl f hf

-- A finite product list suffices even without injectivity if nonidentity is preserved.
private lemma qf_nonzero {φ : groupLanguage.BoundedFormula β n} (h : φ.IsQF) (r : ℕ) :
    ∃ M : ℕ, ∀ (p : β → F r) (v : Fin n → F r), ∃ S : List (F r × F r), S.length ≤ M ∧
      ∀ L : F r → F r, L 1 = 1 → (∀ x, x ≠ 1 → L x ≠ 1) → (∀ q ∈ S, Resp L q) →
        (φ.Realize (L ∘ p) (L ∘ v) ↔ φ.Realize p v) := by
  induction h with
  | falsum => exact ⟨0, fun _ _ => ⟨[], by simp, fun _ _ _ _ => Iff.rfl⟩⟩
  | of_isAtomic h =>
    cases h with
    | rel R _ => exact nomatch R
    | equal s t =>
      obtain ⟨M, hM⟩ := term_transfer (F := F r) (G := F r) s
      obtain ⟨N, hN⟩ := term_transfer (F := F r) (G := F r) t
      refine ⟨M + N + 2, fun p v => ?_⟩
      obtain ⟨S, hS, hs⟩ := hM (Sum.elim p v)
      obtain ⟨T, hT, ht⟩ := hN (Sum.elim p v)
      let x := s.realize (Sum.elim p v)
      let y := t.realize (Sum.elim p v)
      refine ⟨(x,y⁻¹) :: (y,y⁻¹) :: S ++ T, by simp; omega, fun L h1 hn he => ?_⟩
      rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, ← Sum.comp_elim,
        hs _ h1 (fun q hq => he q (by simp [hq])), ht _ h1 (fun q hq => he q (by simp [hq]))]
      refine ⟨fun hxy => ?_, congrArg _⟩
      by_contra hne
      apply hn (x * y⁻¹) (mt mul_inv_eq_one.mp hne)
      have e : L (x * y⁻¹) = L x * L y⁻¹ := he (x,y⁻¹) (by simp)
      have e' : L (y * y⁻¹) = L y * L y⁻¹ := he (y,y⁻¹) (by simp)
      rw [e, show L x = L y from hxy, ← e', mul_inv_cancel, h1]
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨M, hM⟩ := ih₁
    obtain ⟨N, hN⟩ := ih₂
    refine ⟨M + N, fun p v => ?_⟩
    obtain ⟨S, hS, hs⟩ := hM p v
    obtain ⟨T, hT, ht⟩ := hN p v
    refine ⟨S ++ T, by rw [List.length_append]; omega, fun L h1 hn he => ?_⟩
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      hs L h1 hn (fun q hq => he q (List.mem_append_left _ hq)),
      ht L h1 hn (fun q hq => he q (List.mem_append_right _ hq))]

/-- A finite product list suffices even for noninjective syllable substitutions, provided
that no nontrivial syllable goes to the identity. -/
private lemma qf_sub {φ : groupLanguage.BoundedFormula β n} (h : φ.IsQF) (r : ℕ) :
    ∃ M : ℕ, ∀ (p : β → F r) (v : Fin n → F r), ∃ S : List (F r × F r), S.length ≤ M ∧
      ∀ f : C → C, Regular f → (∀ q ∈ S, Resp (sub f) q) →
        (φ.Realize (sub f ∘ p) (sub f ∘ v) ↔ φ.Realize p v) := by
  obtain ⟨M,hM⟩ := qf_nonzero h r
  refine ⟨M,fun p v => ?_⟩
  obtain ⟨S,hS,hs⟩ := hM p v
  exact ⟨S,hS,fun f hf => hs (sub f) (sub_one f) (fun _ => sub_ne f hf)⟩

private lemma univ_sub {φ : groupLanguage.BoundedFormula β n} (h : φ.IsUniversal) (r : ℕ) :
    ∃ M : ℕ, ∀ (p : β → F r) (v : Fin n → F r), ¬ φ.Realize p v →
      ∃ S : List (F r × F r), S.length ≤ M ∧ ∀ f : C → C, Regular f →
        (∀ q ∈ S, Resp (sub f) q) → ¬ φ.Realize (sub f ∘ p) (sub f ∘ v) := by
  induction h with
  | of_isQF h =>
    obtain ⟨M, hM⟩ := qf_sub h r
    refine ⟨M, fun p v hn => ?_⟩
    obtain ⟨S, hS, hs⟩ := hM p v
    exact ⟨S, hS, fun f hf he ht => hn ((hs f hf he).mp ht)⟩
  | all _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M, fun p v hn => ?_⟩
    rw [BoundedFormula.realize_all] at hn
    obtain ⟨x, hx⟩ := not_forall.mp hn
    obtain ⟨S, hS, hs⟩ := hM _ _ hx
    refine ⟨S, hS, fun f hf he ht => hs f hf he ?_⟩
    rw [Fin.comp_snoc]
    exact BoundedFormula.realize_all.mp ht _

lemma compress (d : ι → C) : ∃ (f : C → C) (z : (ι ⊕ ι) ⊕ Fin 3 → C),
    Regular f ∧ (∀ i, f (d i) = d i) ∧ (∀ a, f a ∈ Set.range z) := by
  classical
  let s := fun a : C => a = 1 ∨ a ∈ Set.range d ∨ a⁻¹ ∈ Set.range d
  let b := FreeGroup.of ()
  let f : C → C := fun a => if s a then a else if 0 < (ex a).toAdd then b else b⁻¹
  let z : (ι ⊕ ι) ⊕ Fin 3 → C := Sum.elim (Sum.elim d (fun i => (d i)⁻¹)) ![1,b,b⁻¹]
  have hb : b ≠ 1 := ne_one_of_ex (by rw [ex_u]; omega)
  refine ⟨f, z, ⟨?_, ?_⟩, fun i => ite_eq_left (show s (d i) from
    Or.inr (Or.inl (Set.mem_range_self i))), ?_⟩
  · intro a
    have e : s a⁻¹ ↔ s a := by simp only [s, inv_inv, inv_eq_one]; tauto
    by_cases h : s a
    · simp only [f, e, h, ite_true]
    have ha : (ex a).toAdd ≠ 0 := by
      intro hz
      have := ex_spec a
      rw [hz, zpow_zero] at this
      exact h (Or.inl this.symm)
    simp only [f, e, h, ite_false, map_inv, toAdd_inv]
    split_ifs <;> first | omega | simp
  · intro a
    by_cases h : s a
    · simp [f, h]
    · have ha : a ≠ 1 := fun e => h (Or.inl e)
      simp only [f, h, ite_false]
      split <;> simp [ha, hb]
  · intro a
    unfold f
    split_ifs with h h'
    · rcases h with rfl | ⟨i,rfl⟩ | ⟨i,e⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl (.inl i), rfl⟩
      · exact ⟨.inl (.inr i), show (d i)⁻¹ = a by rw [e, inv_inv]⟩
    · exact ⟨.inr 1, rfl⟩
    · exact ⟨.inr 2, rfl⟩

lemma short_universal [Nonempty (Fin r)] {φ : groupLanguage.BoundedFormula β (n + 1)}
    (h : φ.IsUniversal) : Short r φ := by
  classical
  intro ι _
  obtain ⟨M, hM⟩ := univ_sub h r
  let J := ι ⊕ More M
  let K := (J ⊕ J) ⊕ Fin 3
  let _ := Fintype.ofFinite K
  let e := Fintype.equivFin K
  refine ⟨Fintype.card K, fun u p v hp hv hn => ?_⟩
  rw [BoundedFormula.realize_all] at hn
  obtain ⟨y, hy⟩ := not_forall.mp hn
  obtain ⟨S, hS, hs⟩ := hM _ _ hy
  obtain ⟨a, ha⟩ := products S hS
  obtain ⟨f, z, hf, he, hz⟩ := compress (Sum.elim u a)
  have hu : ∀ i, f (u i) = u i := fun i => he (.inl i)
  have hfix : ∀ i, f (a i) = a i := fun i => he (.inr i)
  have hm : ∀ i j k, a i * a j = a k → f (a i * a j) = f (a i) * f (a j) := by
    intro i j k hk; rw [hk, hfix, hfix, hfix, hk]
  refine ⟨sub f y, z ∘ e.symm, cover_of_mem ?_, ?_⟩
  · rw [syllables_sub _ hf]
    intro q hq
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨t, ht⟩ := hz s.2
    exact ⟨.inr (e t), by simpa using ht⟩
  · have h1 := hs f hf (ha f hf.1 hm)
    rw [Fin.comp_snoc, show sub f ∘ p = p from funext fun i => sub_fixes (hp i) hu,
      show sub f ∘ v = v from funext fun i => sub_fixes (hv i) hu] at h1
    exact h1

lemma cover_list (u : ι → C) {k : ℕ} (l : List (Σ _ : Fin r, C))
    (h : Val l) (hlen : l.length ≤ k) :
    ∃ z : Fin k → C, Covers (Sum.elim u z) (pr (fun i a => FreeGroup.of i ^ (ex a).toAdd) l) := by
  let z := fun i : Fin k => (l[i.val]?.map Sigma.snd).getD 1
  let w : Pattern r (ι ⊕ Fin k) := l.attach.map fun q => (q.val.1, Sum.inr (⟨l.idxOf q.val, by
    exact (List.idxOf_lt_length_of_mem q.property).trans_le hlen⟩ : Fin k))
  have hw : label (Sum.elim u z) w = l := by
    unfold label w
    rw [List.map_map]
    calc
      _ = l.attach.map Subtype.val := by
        apply List.map_congr_left
        intro q _
        refine Sigma.ext rfl (heq_of_eq ?_)
        simp [z, List.getElem?_idxOf q.property]
      _ = l := by simp
  exact ⟨z, w, hw.symm ▸ h, by rw [ev, hw]⟩

lemma wg_length (a b : Fin r) (s k : ℕ) : (wg a b s k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wg, ih]; omega

variable {m : ℕ}

lemma small_covers (u : ι → C) {x : F r} (h : size x ≤ m) :
    ∃ z : Fin m → C, Covers (Sum.elim u z) x := by
  let l := ((word x).map Sigma.snd).toFinset.toList
  have hl : l.length ≤ m := by simpa only [l, Finset.length_toList] using
    (show ((word x).map Sigma.snd).toFinset.card ≤ m from h)
  let z := fun i : Fin m => l[i.val]?.getD 1
  refine ⟨z, cover_of_mem ?_⟩
  intro p hp
  have hmem : p.2 ∈ l := Finset.mem_toList.mpr (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨p,hp,rfl⟩))
  exact ⟨.inr ⟨_,(List.idxOf_lt_length_of_mem hmem).trans_le hl⟩,
    by simp [z,List.getElem?_idxOf hmem]⟩
lemma size_cover [Fintype ι] {u : ι → C} {x : F r} (h : Covers u x) :
    size x ≤ Fintype.card ι := by
  obtain ⟨l,hl,rfl⟩ := h
  rw [size,word,syl_ev _ _ hl,width]
  refine (Finset.card_le_card (t := Finset.univ.image u) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩
lemma size_sub [Fintype ι] {d : C → C} {u : ι → C} (hd : Regular d)
    (h : ∀ a, d a ∈ Set.range u) (x : F r) : size (sub d x) ≤ Fintype.card ι := by
  apply size_cover (u := u)
  apply cover_of_mem
  rw [syllables_sub _ hd]
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact h _

/-- If `φ` holds at a tuple, then boundedly many products show it: `φ` still holds after applying
any map that fixes `1`, sends no other element to `1` and respects these products. -/
def Certificate (r : ℕ) (φ : groupLanguage.BoundedFormula β n) : Prop :=
  ∃ M : ℕ, ∀ (p : β → F r) (v : Fin n → F r), φ.Realize p v →
    ∃ S : List (F r × F r), S.length ≤ M ∧
      ∀ L : F r → F r, L 1 = 1 → (∀ x, x ≠ 1 → L x ≠ 1) → (∀ q ∈ S, Resp L q) →
        φ.Realize (L ∘ p) (L ∘ v)

lemma existential_certificate {φ : groupLanguage.BoundedFormula β n} (h : φ.IsExistential) :
    Certificate r φ := by
  induction h with
  | of_isQF h =>
    obtain ⟨M,hM⟩ := qf_nonzero h r
    refine ⟨M,fun p v hv => ?_⟩
    obtain ⟨S,hS,hs⟩ := hM p v
    exact ⟨S,hS,fun L h1 hn hp => (hs L h1 hn hp).mpr hv⟩
  | ex _ ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨M,fun p v hv => ?_⟩
    obtain ⟨y,hy⟩ := BoundedFormula.realize_ex.mp hv
    obtain ⟨S,hS,hs⟩ := hM p _ hy
    refine ⟨S,hS,fun L h1 hn hp => BoundedFormula.realize_ex.mpr ⟨L y,?_⟩⟩
    have hw := hs L h1 hn hp
    rwa [Fin.comp_snoc] at hw

/-- If replacing exponents by `d` respects a product in `S`, then so does replacing them by `d` and
then `b ^ (±j)` by `X ^ (±1)`, for all but at most `3 * S.length` values `j > 0`. -/
lemma bad_set [Nonempty (Fin r)] (d : C → C) (S : List (F r × F r)) :
    ∃ B : Finset ℕ, B.card ≤ 3 * S.length ∧ ∀ j : ℕ, 0 < j → j ∉ B →
      ∀ (b : Fin r) (X : F r), ∀ q ∈ S, Resp (sub d) q →
        Resp (Lj FreeGroup.of b j X ∘ sub d) q := by
  induction S with
  | nil => exact ⟨∅, by simp⟩
  | cons t S ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨D,hD,hd⟩ := Lj_mul (sub d t.1) (sub d t.2)
    refine ⟨B ∪ D, (Finset.card_union_le _ _).trans (by rw [List.length_cons]; omega), ?_⟩
    intro j hj hn b X q hq hq'
    rw [Finset.mem_union,not_or] at hn
    rcases List.mem_cons.mp hq with rfl | hmem
    · unfold Resp at *
      simp only [Function.comp_apply,hq']
      exact hd _ hj hn.2 _ FreeGroup.of b X
    exact h _ hj hn.1 b X q hmem hq'

/-- Substituting for `b ^ (±j)` fixes the elements covered by a palette of smaller exponents. -/
lemma fixes_Lj {u : ι → C} {x : F r} (h : Covers u x) (b : Fin r) (j : ℕ)
    (hj : ∀ i, (ex (u i)).toAdd.natAbs < j) (X : F r) : Lj FreeGroup.of b j X x = x := by
  obtain ⟨l,hl,rfl⟩ := h
  unfold Lj
  rw [syl_ev _ _ hl]
  apply pr_congr
  intro q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  have k := hj p.2
  have h₁ : (ex (u p.2)).toAdd ≠ (j : ℤ) := by omega
  have h₂ : (ex (u p.2)).toAdd ≠ -(j : ℤ) := by omega
  simp [fj,h₁,h₂]

/-- For `r ≥ 2`, there is a word `w` with boundedly many exponents outside the palette such that,
for any `M` products and any wide `y`, some map fixes `1` and the covered elements, sends no other
element to `1`, respects these products and sends `w` to `y`. -/
lemma probe (hr : 2 ≤ r) (M : ℕ) (ι : Type) [Finite ι] :
    ∃ k : ℕ, ∀ u : ι → C, ∃ (w : F r) (z : Fin k → C), Covers (Sum.elim u z) w ∧
      ∀ S : List (F r × F r), S.length ≤ M → ∀ y : F r, k < size y →
        ∃ L : F r → F r, L 1 = 1 ∧ (∀ x, x ≠ 1 → L x ≠ 1) ∧ (∀ q ∈ S, Resp L q) ∧
          (∀ x, Covers u x → L x = x) ∧ L w = y := by
  classical
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let _ : Nonempty (Fin r) := ⟨a⟩
  let _ := Fintype.ofFinite ι
  let N := 3 * M + 1
  let len := 2 * N + 1
  let J := (ι ⊕ Fin len) ⊕ More M
  let Z := (J ⊕ J) ⊕ Fin 3
  let m := Fintype.card Z
  let k := 2 * (3 * m + 3) + 1 + len + 2
  refine ⟨k, fun u => ?_⟩
  let s := ∑ i, (ex (u i)).toAdd.natAbs
  let l := wg a b s N
  have hl : Val l := wg_val hab s N
  have hlen : l.length = len := wg_length a b s N
  let w := eval l
  obtain ⟨z,hz⟩ := cover_list u l hl (k := len) hlen.le
  have hw : size w ≤ k := by
    rw [size, show word w = l from word_eval hl]
    exact (width_len l).trans (by unfold k; omega)
  obtain ⟨z',hz'⟩ := small_covers u hw
  refine ⟨w,z',hz',fun S hS y hy => ?_⟩
  obtain ⟨c,hc⟩ := products S hS
  obtain ⟨d,v,hd,hfix,hv⟩ := compress (Sum.elim (Sum.elim u z) c)
  have hfix' : ∀ i, d (c i) = c i := fun i => hfix (.inr i)
  have hresp : ∀ q ∈ S, Resp (sub d) q := hc d hd.1 (by
    intro i j k he
    rw [he,hfix',hfix',hfix',he])
  obtain ⟨B,hB,hbad⟩ := bad_set d S
  obtain ⟨j,hj,hn⟩ : ∃ j ∈ Finset.Ioc s (s + N), j ∉ B := by
    by_contra! he
    have hc := Finset.card_le_card (show Finset.Ioc s (s + N) ⊆ B from fun x h => he _ h)
    rw [Nat.card_Ioc] at hc
    unfold N at hc; omega
  rw [Finset.mem_Ioc] at hj
  have ho : Once b j l := wg_once hab s N hj.1 hj.2
  obtain ⟨X,hX,he⟩ := solve_large (m := m) (y := y) ho (by rw [hlen]; exact hy)
  let L := Lj FreeGroup.of b j X ∘ sub d
  refine ⟨L, ?_, ?_, fun q hq => hbad j (by omega) hn b X _ hq (hresp q hq), ?_, ?_⟩
  · rw [show L 1 = Lj FreeGroup.of b j X (sub d 1) from rfl,sub_one,Lj_one]
  · intro x hx
    exact decode_ne b j X hX (size_sub hd hv x) (sub_ne _ hd hx)
  · intro x hx
    have hu : ∀ i, d (u i) = u i := fun i => hfix (.inl (.inl i))
    rw [show L x = Lj FreeGroup.of b j X (sub d x) from rfl, sub_fixes hx hu]
    apply fixes_Lj hx
    intro i
    have hi : (ex (u i)).toAdd.natAbs ≤ s :=
      Finset.single_le_sum (f := fun t => (ex (u t)).toAdd.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hi.trans_lt hj.1
  · have hdw : sub d w = w := sub_fixes hz (fun i => hfix (.inl i))
    rw [show L w = Lj FreeGroup.of b j X (sub d w) from rfl,hdw]
    exact he

private lemma generic_of_certificate (hr : 2 ≤ r) {φ : groupLanguage.BoundedFormula β (n + 1)}
    (h : Certificate r φ) (ι : Type) [Finite ι] :
    ∃ k : ℕ, ∀ u : ι → C, ∃ (w : F r) (z : Fin k → C), Covers (Sum.elim u z) w ∧
      ∀ (p : β → F r) (v : Fin n → F r), (∀ i, Covers u (p i)) → (∀ i, Covers u (v i)) →
        φ.Realize p (Fin.snoc v w) → ∀ y : F r, k < size y → φ.Realize p (Fin.snoc v y) := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨k,hk⟩ := probe hr M ι
  refine ⟨k,fun u => ?_⟩
  obtain ⟨w,z,hw,H⟩ := hk u
  refine ⟨w,z,hw,fun p v hp hv ht y hy => ?_⟩
  obtain ⟨S,hS,hs⟩ := hM p _ ht
  obtain ⟨L,h1,hn,hr,hf,he⟩ := H S hS y hy
  have hlt := hs L h1 hn hr
  rwa [Fin.comp_snoc,show L ∘ p = p from funext fun i => hf _ (hp i),
    show L ∘ v = v from funext fun i => hf _ (hv i),he] at hlt

private lemma short_of_certificate (hr : 2 ≤ r) {φ : groupLanguage.BoundedFormula β (n + 1)}
    (h : Certificate r φ) : Short r φ := by
  intro ι _
  obtain ⟨k,hk⟩ := generic_of_certificate hr h ι
  refine ⟨k,fun u p v hp hv hn => ?_⟩
  obtain ⟨w,z,hw,H⟩ := hk u
  rw [BoundedFormula.realize_all] at hn
  obtain ⟨y,hy⟩ := not_forall.mp hn
  rcases le_or_gt (size y) k with hle | hgt
  · obtain ⟨z',hz'⟩ := small_covers u hle
    exact ⟨y,z',hz',hy⟩
  exact ⟨w,z,hw,fun ht => hy (H p v hp hv ht y hgt)⟩

/-- For `r ≥ 2`, existential formulas have short counterexamples. -/
theorem short_existential (hr : 2 ≤ r) {β : Type} [Finite β]
    {φ : groupLanguage.BoundedFormula β (n + 1)} (h : φ.IsExistential) : Short r φ :=
  short_of_certificate hr (existential_certificate h)

end Palette.Internal
