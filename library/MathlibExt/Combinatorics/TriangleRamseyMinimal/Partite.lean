/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.HalesJewett
import MathlibExt.Combinatorics.Ramsey

/-!
# Canonical copies of labeled graphs

Fix a finite nonempty palette. For a finite partially labeled graph with no
monochromatic triangle, build another such graph where every symmetric coloring
by the palette admits an induced copy on which the colors depend only on the
labels. First make the colors uniform for
each pair of parts and label, then choose parts by the finite Ramsey theorem.

To treat one pair of parts, use words whose letters are edges carrying the
specified label. Each line gives a copy. Vertices outside the two parts record
the entire line. On the two parts themselves, copies can overlap, and the
variable coordinates ensure that the copies agree on all labels there.
-/

noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

variable {V W I K : Type}

/-- A symmetric partial labeling of pairs, single-valued and with no
monochromatic triangle. The triangle condition also excludes loops. -/
public structure Pattern (V K : Type) where
  edge : V → V → K → Prop
  symm : ∀ {x y c}, edge x y c → edge y x c
  unique : ∀ {x y c d}, edge x y c → edge x y d → c = d
  avoid : ∀ {x y z c}, edge x y c → edge y z c → edge z x c → False

public theorem Pattern.ne (P : Pattern V K) {x y : V} {c : K} (e : P.edge x y c) : x ≠ y := by
  rintro rfl
  exact P.avoid e e e

private structure Picture (V I K : Type) extends Pattern V K where
  part : V → I
  sep : ∀ {x y c}, edge x y c → part x ≠ part y

private structure Copy (P : Picture V I K) (Q : Picture W I K) (f : V → W) : Prop where
  inj : Function.Injective f
  part : ∀ x, Q.part (f x) = P.part x
  edge : ∀ x y c, Q.edge (f x) (f y) c ↔ P.edge x y c

namespace Picture

variable (P : Picture V I K) (i j : I) (c : K)

private abbrev Letter :=
  {e : V × V // P.part e.1 = i ∧ P.part e.2 = j ∧ P.edge e.1 e.2 c}

variable [DecidableEq I] {D : Type}

-- A variable position remembers the old vertex. A fixed position records the
-- appropriate endpoint in the slice and the full letter outside the slice.
private def fixed (p : I) (a : P.Letter i j c) : V ⊕ P.Letter i j c :=
  if p = i then Sum.inl a.val.1 else if p = j then Sum.inl a.val.2 else Sum.inr a

private abbrev Space (D : Type) := I × (D → V ⊕ P.Letter i j c)

private def send (l : Combinatorics.Line (P.Letter i j c) D) (x : V) : P.Space i j c D :=
  (P.part x, fun t ↦ (l.idxFun t).elim (Sum.inl x) (P.fixed i j c (P.part x)))

variable {P i j c} {l m : Combinatorics.Line (P.Letter i j c) D} {x y u v : V}

private theorem inj_send (l : Combinatorics.Line (P.Letter i j c) D) :
    Function.Injective (P.send i j c l) := by
  intro x y h
  obtain ⟨t, ht⟩ := l.proper
  have he := congrFun (congrArg Prod.snd h) t
  simpa [send, ht] using he

private theorem outside (hx : P.part x ≠ i) (hy : P.part x ≠ j)
    (h : P.send i j c l x = P.send i j c m u) : l = m := by
  have hp : P.part x = P.part u := congrArg Prod.fst h
  apply Combinatorics.Line.ext
  funext t
  have he := congrFun (congrArg Prod.snd h) t
  cases hl : l.idxFun t <;> cases hm : m.idxFun t <;>
    simp only [send, fixed, hl, hm, ← hp, hx, hy, ↓reduceIte, Option.elim_none,
      Option.elim_some, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] at he ⊢
  assumption

-- A variable position of l is either variable in m as well or reads a
-- focused edge. In the second case the label is forced.
private theorem coincide (hx : P.send i j c l x = P.send i j c m u)
    (hy : P.send i j c l y = P.send i j c m v) (hne : P.part x ≠ P.part y) :
    (x = u ∧ y = v) ∨ P.edge x y c := by
  have hpx : P.part x = P.part u := congrArg Prod.fst hx
  have hpy : P.part y = P.part v := congrArg Prod.fst hy
  obtain ⟨t, ht⟩ := l.proper
  have ex := congrFun (congrArg Prod.snd hx) t
  have ey := congrFun (congrArg Prod.snd hy) t
  cases hm : m.idxFun t with
  | none =>
    simp only [send, ht, hm, Option.elim_none, Sum.inl.injEq] at ex ey
    exact Or.inl ⟨ex, ey⟩
  | some a =>
    simp only [send, ht, hm, Option.elim_none, Option.elim_some, fixed, ← hpx, ← hpy] at ex ey
    right
    have he := a.property.2.2
    have hs := P.symm he
    split at ex <;> split at ey <;> grind

private theorem reflect_edge {d : K} (hx : P.send i j c l x = P.send i j c m u)
    (hy : P.send i j c l y = P.send i j c m v) (h : P.edge u v d) : P.edge x y d := by
  have hpx : P.part x = P.part u := congrArg Prod.fst hx
  have hpy : P.part y = P.part v := congrArg Prod.fst hy
  have hn := P.sep h
  rcases coincide hx hy (by rwa [hpx, hpy]) with ⟨rfl, rfl⟩ | he
  · exact h
  rcases coincide hx.symm hy.symm hn with ⟨rfl, rfl⟩ | hu
  · exact h
  rwa [P.unique h hu]

variable (P i j c) (D : Type)

private def joined (a b : P.Space i j c D) (d : K) : Prop :=
  ∃ l x y, P.send i j c l x = a ∧ P.send i j c l y = b ∧ P.edge x y d

variable {P i j c D} {a b z : P.Space i j c D} {d : K}

private theorem joined_sep (h : P.joined i j c D a b d) : a.1 ≠ b.1 := by
  obtain ⟨_, _, _, rfl, rfl, he⟩ := h
  exact P.sep he

private theorem triangle (ha : a.1 ≠ i) (ha' : a.1 ≠ j)
    (hab : P.joined i j c D a b d) (hbz : P.joined i j c D b z d)
    (hza : P.joined i j c D z a d) : False := by
  obtain ⟨l, x, y, rfl, rfl, hxy⟩ := hab
  obtain ⟨m, u, v, rfl, he, huv⟩ := hza
  obtain rfl := outside ha ha' he.symm
  obtain rfl := inj_send _ he
  obtain ⟨_, _, _, h1, h2, h3⟩ := hbz
  exact P.avoid hxy (reflect_edge h1.symm h2.symm h3) huv

private def overlay (P : Picture V I K) (i j : I) (c : K) (D : Type) :
    Picture (P.Space i j c D) I K where
  edge := P.joined i j c D
  part := Prod.fst
  sep := joined_sep
  symm := by
    rintro _ _ _ ⟨l, x, y, rfl, rfl, h⟩
    exact ⟨l, y, x, rfl, rfl, P.symm h⟩
  unique := by
    rintro _ _ _ _ ⟨l, x, y, rfl, rfl, h⟩ ⟨_, _, _, hx, hy, h'⟩
    exact P.unique h (reflect_edge hx.symm hy.symm h')
  avoid := by
    intro a b z d h g f
    have h1 := joined_sep h
    have h2 := joined_sep g
    have h3 := joined_sep f
    have e1 := fun ha ha' ↦ triangle ha ha' h g f
    have e2 := fun hb hb' ↦ triangle hb hb' g f h
    have e3 := fun hz hz' ↦ triangle hz hz' f h g
    by_cases ha : a.1 = i <;> by_cases hb : b.1 = i <;> by_cases hz : z.1 = i <;> grind

private theorem copy_send (l : Combinatorics.Line (P.Letter i j c) D) :
    Copy P (P.overlay i j c D) (P.send i j c l) where
  inj := inj_send l
  part _ := rfl
  edge x y d := by
    constructor
    · rintro ⟨_, _, _, hx, hy, he⟩
      exact reflect_edge hx.symm hy.symm he
    · exact fun he ↦ ⟨l, x, y, rfl, rfl, he⟩

private def uniform (P : Picture V I K) (χ : V → V → K) (t : I × I × K) : Prop :=
  ∃ d, ∀ x y, P.part x = t.1 → P.part y = t.2.1 → P.edge x y t.2.2 → χ x y = d

omit [DecidableEq I] in
private theorem focus [Finite V] [Finite I] [Finite K]
    (P : Picture V I K) (i j : I) (c : K) :
    ∃ (W : Type) (_ : Finite W) (Q : Picture W I K), ∀ χ : W → W → K,
      ∃ f, Copy P Q f ∧ P.uniform (fun x y ↦ χ (f x) (f y)) (i, j, c) := by
  classical
  obtain ⟨D, _, hD⟩ := Combinatorics.Line.exists_mono_in_high_dimension (P.Letter i j c) K
  refine ⟨P.Space i j c D, inferInstance, P.overlay i j c D, ?_⟩
  intro χ
  let L (w : D → P.Letter i j c) : P.Space i j c D := (i, fun t ↦ Sum.inl (w t).val.1)
  let R (w : D → P.Letter i j c) : P.Space i j c D := (j, fun t ↦ Sum.inl (w t).val.2)
  obtain ⟨l, d, hl⟩ := hD fun w ↦ χ (L w) (R w)
  refine ⟨_, copy_send l, d, ?_⟩
  intro x y hx hy hxy
  change P.part x = i at hx
  change P.part y = j at hy
  have hji : j ≠ i := by simpa [hx, hy] using (P.sep hxy).symm
  let a : P.Letter i j c := ⟨(x, y), hx, hy, hxy⟩
  have el : P.send i j c l x = L (l a) := by
    refine Prod.ext hx ?_
    funext t
    cases he : l.idxFun t <;> simp [L, send, fixed, he, hx, a]
  have er : P.send i j c l y = R (l a) := by
    refine Prod.ext hy ?_
    funext t
    cases he : l.idxFun t <;> simp [R, send, fixed, he, hy, hji, a]
  change χ (P.send i j c l x) (P.send i j c l y) = d
  rw [el, er]
  exact hl a

omit [DecidableEq I] in
private theorem focus_all [Finite V] [Finite I] [Finite K]
    (P : Picture V I K) (ts : List (I × I × K)) :
    ∃ (W : Type) (_ : Finite W) (Q : Picture W I K), ∀ χ : W → W → K,
      ∃ f, Copy P Q f ∧ ∀ t ∈ ts, P.uniform (fun x y ↦ χ (f x) (f y)) t := by
  induction ts with
  | nil =>
    exact ⟨V, inferInstance, P, fun _ ↦
      ⟨id, ⟨Function.injective_id, fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl⟩, by simp⟩⟩
  | cons t ts ih =>
    obtain ⟨U, _, Q, hQ⟩ := ih
    obtain ⟨W, hw, R, hR⟩ := Q.focus t.1 t.2.1 t.2.2
    refine ⟨W, hw, R, ?_⟩
    intro χ
    obtain ⟨g, hg, d, hd⟩ := hR χ
    obtain ⟨f, hf, hu⟩ := hQ (fun x y ↦ χ (g x) (g y))
    refine ⟨g ∘ f, ⟨hg.inj.comp hf.inj, fun x ↦ (hg.part _).trans (hf.part x),
      fun x y c ↦ (hg.edge _ _ c).trans (hf.edge x y c)⟩, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨d, fun x y hx hy e ↦ hd (f x) (f y) ((hf.part x).trans hx)
        ((hf.part y).trans hy) ((hf.edge _ _ _).mpr e)⟩
    · exact hu s hs

end Picture

/-- For finite vertex and color types and at least one color, some `Fin N` admits
a monochromatic embedding of all distinct pairs from the vertex type for every
coloring of its finite subsets. This is `Ramsey.ramsey_two_uniform` transported
along finite equivalences. -/
public theorem homogeneous_pairs (V K : Type) [Finite V] [Finite K] [Nonempty K] :
    ∃ N : ℕ, ∀ χ : Finset (Fin N) → K, ∃ (f : V ↪ Fin N) (d : K),
      ∀ x y, x ≠ y → χ {f x, f y} = d := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite K
  obtain ⟨N, hN⟩ := Ramsey.ramsey_two_uniform (k := Fintype.card V)
    (Fintype.card_pos (α := K))
  refine ⟨N, fun χ ↦ ?_⟩
  obtain ⟨S, hs, d, hd⟩ := hN (fun s ↦ Fintype.equivFin K (χ s))
  let e : V ≃ S := Fintype.equivOfCardEq (by rwa [Fintype.card_coe, eq_comm])
  let f : V ↪ Fin N := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨f, (Fintype.equivFin K).symm d, fun x y hxy ↦ ?_⟩
  apply (Fintype.equivFin K).eq_symm_apply.mpr
  apply hd
  exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (e x).property
    (Finset.singleton_subset_iff.mpr (e y).property), Finset.card_pair (f.injective.ne hxy)⟩

private def copies (P : Pattern V K) (I : Type) : Picture ((V ↪ I) × V) I K where
  part a := a.1 a.2
  edge a b d := a.1 = b.1 ∧ P.edge a.2 b.2 d
  symm h := ⟨h.1.symm, P.symm h.2⟩
  unique h g := P.unique h.2 g.2
  avoid h g f := P.avoid h.2 g.2 f.2
  sep := by
    rintro ⟨a, x⟩ ⟨b, y⟩ _ ⟨e, h⟩
    change a = b at e
    subst b
    exact a.injective.ne (P.ne h)

private theorem vector [DecidableEq I] [Nonempty K] (P : Picture V I K)
    (χ : V → V → K) (hs : ∀ x y, χ x y = χ y x) (hu : ∀ t, P.uniform χ t) :
    ∃ ψ : Finset I → K → K, ∀ x y c, P.edge x y c → χ x y = ψ {P.part x, P.part y} c := by
  classical
  have aux (s : Finset I) (c : K) : ∃ d, ∀ x y, P.edge x y c →
      ({P.part x, P.part y} : Finset I) = s → χ x y = d := by
    by_cases h : ∃ x y, P.edge x y c ∧ ({P.part x, P.part y} : Finset I) = s
    · obtain ⟨a, b, hab, rfl⟩ := h
      obtain ⟨d, hd⟩ := hu (P.part a, P.part b, c)
      refine ⟨d, fun x y he heq ↦ ?_⟩
      have hx : P.part x ∈ ({P.part a, P.part b} : Finset I) := by rw [← heq]; simp
      have hy : P.part y ∈ ({P.part a, P.part b} : Finset I) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hn := P.sep he
      rcases hx with hx | hx
      · exact hd x y hx (hy.resolve_left (hx ▸ hn.symm)) he
      · exact (hs x y).trans (hd y x (hy.resolve_right (hx ▸ hn.symm)) hx (P.symm he))
    · exact ⟨Classical.arbitrary K, fun x y he eq ↦ (h ⟨x, y, he, eq⟩).elim⟩
  choose ψ hψ using aux
  exact ⟨ψ, fun x y c he ↦ hψ _ c x y he rfl⟩

/-- Given a finite pattern and a finite nonempty palette of its labels, there
is a finite pattern on the same palette such that every symmetric coloring
of the new vertex pairs with that palette admits an induced labeled copy of
the original, with the auxiliary color on each edge depending only on its label. -/
public theorem Pattern.canonical [Finite V] [Finite K] [Nonempty K] (P : Pattern V K) :
    ∃ (W : Type) (_ : Finite W) (Q : Pattern W K), ∀ χ : W → W → K,
      (∀ x y, χ x y = χ y x) → ∃ (f : V ↪ W) (σ : K → K),
        (∀ x y c, Q.edge (f x) (f y) c ↔ P.edge x y c) ∧
        ∀ x y c, P.edge x y c → χ (f x) (f y) = σ c := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨N, hN⟩ := homogeneous_pairs V (K → K)
  let R := copies P (Fin N)
  obtain ⟨W, hw, Q, hQ⟩ := R.focus_all Finset.univ.toList
  refine ⟨W, hw, Q.toPattern, fun χ hs ↦ ?_⟩
  obtain ⟨g, hg, hu⟩ := hQ χ
  obtain ⟨ψ, hψ⟩ := vector R (fun a b ↦ χ (g a) (g b)) (fun _ _ ↦ hs _ _)
    (fun t ↦ hu t (by simp))
  obtain ⟨f, σ, hf⟩ := hN ψ
  refine ⟨⟨fun x ↦ g (f, x), fun _ _ e ↦ congrArg Prod.snd (hg.inj e)⟩, σ, ?_, ?_⟩
  · intro x y c
    exact (hg.edge (f, x) (f, y) c).trans (and_iff_right rfl)
  · intro x y c he
    exact (hψ (f, x) (f, y) c ⟨rfl, he⟩).trans
      (congrFun (hf x y (P.ne he)) c)

namespace Pattern

-- Auxiliary triangles on disjoint triples. The two edges through 0 have
-- the first label, and the edge opposite 0 has the second.
private def controlLabel (t : K × K) (a b : Fin 3) : K :=
  if a = 0 ∨ b = 0 then t.1 else t.2

private def controls (K : Type) : Pattern ((K × K) × Fin 3) K where
  edge x y c := x.1 = y.1 ∧ x.1.1 ≠ x.1.2 ∧ x.2 ≠ y.2 ∧ controlLabel x.1 x.2 y.2 = c
  symm := by
    rintro ⟨s, x⟩ ⟨t, y⟩ c ⟨e, h, hn, hc⟩
    change s = t at e
    subst t
    exact ⟨rfl, h, hn.symm, by simpa [controlLabel, or_comm] using hc⟩
  unique h g := h.2.2.2.symm.trans g.2.2.2
  avoid := by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨u, z⟩ c ⟨e, h, hn, hc⟩ ⟨f, _, hm, hd⟩ ⟨_, _, hp, he⟩
    change s = t at e
    change t = u at f
    subst t u
    simp only [controlLabel] at hc hd he
    change x ≠ y at hn
    change y ≠ z at hm
    change z ≠ x at hp
    change s.1 ≠ s.2 at h
    split at hc <;> split at hd <;> split at he <;> first | omega | grind

private def union (P : Pattern V K) (Q : Pattern W K) : Pattern (V ⊕ W) K where
  edge x y d := match x, y with
    | .inl a, .inl b => P.edge a b d
    | .inr a, .inr b => Q.edge a b d
    | _, _ => False
  symm := by
    intro x y c h
    cases x <;> cases y <;> first | exact P.symm h | exact Q.symm h | exact False.elim h
  unique := by
    intro x y c d h g
    cases x <;> cases y <;> first | exact P.unique h g | exact Q.unique h g | exact False.elim h
  avoid := by
    intro x y z c h g f
    cases x <;> cases y <;> cases z <;>
      first | exact P.avoid h g f | exact Q.avoid h g f | exact h | exact g

/-- For finite vertices and a finite nonempty palette, some finite pattern
forces the following. Every symmetric coloring of its pairs by the palette
with no monochromatic triangle on its edges has an induced labeled copy of
`P` on which the colors are a permutation of the labels. -/
public theorem rigid [Finite V] [Finite K] [Nonempty K] (P : Pattern V K) :
    ∃ (W : Type) (_ : Finite W) (Q : Pattern W K), ∀ χ : W → W → K,
      (∀ x y, χ x y = χ y x) →
      (∀ x y z a b c, Q.edge x y a → Q.edge y z b → Q.edge z x c →
        χ x y = χ y z → χ y z = χ z x → False) →
      ∃ (f : V ↪ W) (σ : K ≃ K), (∀ x y c, Q.edge (f x) (f y) c ↔ P.edge x y c) ∧
        ∀ x y c, P.edge x y c → χ (f x) (f y) = σ c := by
  classical
  let R := P.union (controls K)
  obtain ⟨W, hw, Q, hQ⟩ := R.canonical
  refine ⟨W, hw, Q, fun χ hs ha ↦ ?_⟩
  obtain ⟨f, σ, hf, hσ⟩ := hQ χ hs
  have hi : Function.Injective σ := by
    intro a b hab
    by_contra hn
    let p (i : Fin 3) : V ⊕ ((K × K) × Fin 3) := Sum.inr ((a, b), i)
    have h1 : R.edge (p 0) (p 1) a := ⟨rfl, hn, by simp, rfl⟩
    have h2 : R.edge (p 1) (p 2) b := ⟨rfl, hn, by simp, rfl⟩
    have h3 : R.edge (p 2) (p 0) a := ⟨rfl, hn, by simp, rfl⟩
    exact ha _ _ _ a b a ((hf _ _ _).mpr h1) ((hf _ _ _).mpr h2) ((hf _ _ _).mpr h3)
      ((hσ _ _ _ h1).trans (hab.trans (hσ _ _ _ h2).symm))
      ((hσ _ _ _ h2).trans (hab.symm.trans (hσ _ _ _ h3).symm))
  exact ⟨⟨fun x ↦ f (Sum.inl x), f.injective.comp Sum.inl_injective⟩,
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),
    fun x y c ↦ hf (.inl x) (.inl y) c, fun x y c ↦ hσ (.inl x) (.inl y) c⟩

end Pattern

end MathlibExt.Combinatorics.TriangleRamseyMinimal
