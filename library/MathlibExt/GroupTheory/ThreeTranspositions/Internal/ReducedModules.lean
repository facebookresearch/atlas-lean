/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Set.Finite.Lattice

/-!
# Centralizers and modules in the commuting graph of a reflection system

An equivalence invariant under conjugation must be trivial when every point
product belongs to every nontrivial normal subgroup. This rules out modules
of the graph, by taking finite unions through a common vertex. The resulting
centralizer criterion detects partial commuting traces on finite subspaces.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

/- Hypotheses for the commuting graph after passing to a normally generating
class with all pair products in every nontrivial normal subgroup. -/
public structure Reduced (G : Type) [Group G] (D : Set G) : Prop where
  stable : ∀ g, ∀ x ∈ D, g * x * g⁻¹ ∈ D
  sq : ∀ x ∈ D, x ^ 2 = 1
  cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹
  moves : ∀ x ∈ D, ∃ g : G, ¬ Commute x g
  supports : ∃ S : Set G, S.Finite ∧ S ⊆ D ∧ Subgroup.closure S = ⊤
  pairs : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → ∀ x ∈ D, ∀ y ∈ D, x * y⁻¹ ∈ H
  edge : ∃ x ∈ D, ∃ y ∈ D, Commute x y ∧ x ≠ y

namespace Reduced

variable {G : Type} [Group G] {D : Set G} {a b x y t : G}

private def R (g x : G) := g * x * g⁻¹

private lemma comp (g h x : G) : R (g * h) x = R g (R h x) := by simp [R, mul_assoc]

private lemma undo (g x : G) : R g (R g⁻¹ x) = x := by simp [R, mul_assoc]

private lemma back (g x : G) : R g⁻¹ (R g x) = x := by simp [R, mul_assoc]

private lemma fixed (g x : G) : R g x = x ↔ Commute g x := by
  rw [R, mul_inv_eq_iff_eq_mul]; rfl

private lemma commute (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma shift (g x y : G) : Commute (R g x) y ↔ Commute x (R g⁻¹ y) := by
  rw [← commute g x (R g⁻¹ y), undo]

private structure Cong (D : Set G) (f : G → G → Prop) : Prop where
  refl : ∀ x ∈ D, f x x
  sym : ∀ {x y}, x ∈ D → y ∈ D → f x y → f y x
  trans : ∀ {x y z}, x ∈ D → y ∈ D → z ∈ D → f x y → f y z → f x z
  map : ∀ g, ∀ {x y}, x ∈ D → y ∈ D → f x y → f (R g x) (R g y)

variable (s : Reduced G D)
include s

private lemma mem (g : G) (hx : x ∈ D) : R g x ∈ D := s.stable _ _ hx

private lemma swap (hx : x ∈ D) (hy : y ∈ D) (n : ¬ Commute x y) : R x y = R y x :=
  s.cross _ hx _ hy n

private lemma twice (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  rw [← comp, ← pow_two, s.sq _ hx]; simp [R]

private lemma generate : Subgroup.closure D = ⊤ := by
  obtain ⟨S, _, sub, g⟩ := s.supports
  exact top_unique (g ▸ (Subgroup.closure_mono sub : Subgroup.closure S ≤ Subgroup.closure D))

open Subgroup in
private lemma mover (hx : x ∈ D) {S : Set G} (gen : closure S = ⊤) : ∃ y ∈ S, ¬ Commute x y := by
  by_contra! all
  have h : x ∈ centralizer S := mem_centralizer_iff.mpr fun y hy => (all y hy).symm.eq
  rw [← centralizer_closure, gen] at h
  obtain ⟨g, m⟩ := s.moves x hx
  exact m (show Commute g x from mem_centralizer_iff.mp h g (mem_top _)).symm

private lemma mixed {f : G → G → Prop} (c : Cong D f) (ha : a ∈ D) (hb : b ∈ D)
    (ht : t ∈ D) (eq : f a b) (at' : Commute a t) (bt : ¬ Commute b t) : f t (R b t) := by
  have z := c.map t ha hb eq
  rw [(fixed t a).mpr at'.symm, ← s.swap hb ht bt] at z
  have w := c.map b ha (s.mem b ht) z
  rw [s.twice hb] at w
  have ba := c.map b ha hb eq
  rw [(fixed _ _).mpr (Commute.refl _)] at ba
  exact c.trans ht hb (s.mem b ht)
    (c.trans ht (s.mem b ha) hb (c.sym (s.mem b ha) ht w) ba)
    (c.trans hb ha (s.mem b ht) (c.sym ha hb eq) z)

private lemma compare {f : G → G → Prop} (c : Cong D f) (ha : a ∈ D) (hb : b ∈ D)
    (eq : f a b) (ht : t ∈ D) : f (R a t) (R b t) := by
  by_cases h : Commute a t
  · rw [(fixed _ _).mpr h]
    by_cases k : Commute b t
    · rw [(fixed _ _).mpr k]; exact c.refl _ ht
    exact s.mixed c ha hb ht eq h k
  by_cases k : Commute b t
  · rw [(fixed _ _).mpr k]
    exact c.sym ht (s.mem a ht) (s.mixed c hb ha ht (c.sym ha hb eq) k h)
  rw [s.swap ha ht h, s.swap hb ht k]
  exact c.map t ha hb eq

private def kernel (s : Reduced G D) {f : G → G → Prop} (c : Cong D f) : Subgroup G where
  carrier := {g | ∀ x ∈ D, f (R g x) x}
  one_mem' := by intro x hx; simpa [R] using c.refl x hx
  mul_mem' := by
    intro g h hg hh x hx
    rw [comp]
    exact c.trans (s.mem _ (s.mem _ hx)) (s.mem _ hx) hx (hg _ (s.mem _ hx)) (hh _ hx)
  inv_mem' := by
    intro g hg x hx
    have h := hg _ (s.mem g⁻¹ hx)
    rw [undo] at h
    exact c.sym hx (s.mem _ hx) h

private lemma primitive {f : G → G → Prop} (c : Cong D f) (ha : a ∈ D) (hb : b ∈ D)
    (ne : a ≠ b) (eq : f a b) (hx : x ∈ D) (hy : y ∈ D) : f x y := by
  let K := s.kernel c
  have kn : K.Normal := by
    constructor
    intro h hh g u hu
    have e := c.map g (s.mem h (s.mem g⁻¹ hu)) (s.mem g⁻¹ hu) (hh _ (s.mem _ hu))
    rw [undo] at e
    rw [comp, comp]
    exact e
  have ab : a * b⁻¹ ∈ K := by
    intro z hz
    rw [comp]
    have e := s.compare c ha hb eq (s.mem b⁻¹ hz)
    rwa [undo] at e
  have nz : K ≠ ⊥ := fun h => ne (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (h ▸ ab)))
  have acts (g : G) (hg : g ∈ D) (t : G) (ht : t ∈ D) : f (R g t) t := by
    have e : g * t⁻¹ ∈ K := s.pairs K kn nz _ hg _ ht
    have l := e _ ht
    rw [comp, (fixed _ _).mpr (Commute.refl t).inv_left] at l
    exact l
  have all (g : G) (t : G) (ht : t ∈ D) : f (R g t) t := by
    have top : K = ⊤ := by
      apply top_unique
      rw [← s.generate]
      exact (Subgroup.closure_le K).mpr (fun u hu => acts u hu)
    exact (show g ∈ K by rw [top]; exact Subgroup.mem_top _) t ht
  by_contra bad
  have cent : ∀ g : G, Commute (R g x) y := by
    intro g
    by_contra m
    have h := acts y hy _ (s.mem g hx)
    rw [← s.swap (s.mem _ hx) hy m] at h
    exact bad (c.trans hx (s.mem _ hx) hy (c.sym (s.mem _ hx) hx (all g _ hx))
      (c.trans (s.mem _ hx) (s.mem _ hy) hy (c.sym (s.mem _ hy) (s.mem _ hx) h)
        (acts _ (s.mem _ hx) _ hy)))
  let H := Subgroup.closure (Set.range (fun g : G => R g x))
  have hn : H.Normal := by
    constructor
    intro u hu g
    have le : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨k, rfl⟩
      exact Subgroup.subset_closure (k := Set.range (fun a : G => R a x)) ⟨g * k, comp _ _ _⟩
    exact le hu
  have mx : x ∈ H := Subgroup.subset_closure (k := Set.range (fun g : G => R g x))
    ⟨1, by simp [R]⟩
  have nH : H ≠ ⊥ := by
    intro e
    obtain ⟨g, h⟩ := s.moves _ hx
    have x1 : x = 1 := Subgroup.mem_bot.mp (e ▸ mx)
    exact h (by rw [x1]; exact Commute.one_left _)
  have htop : H = ⊤ := by
    apply top_unique
    rw [← s.generate]
    apply (Subgroup.closure_le _).mpr
    intro u hu
    simpa using H.mul_mem (s.pairs H hn nH u hu x hx) mx
  have yc : y ∈ Subgroup.centralizer (Set.range fun g : G => R g x) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    exact (cent g).eq
  rw [← Subgroup.centralizer_closure, show Subgroup.closure _ = ⊤ from htop] at yc
  obtain ⟨g, h⟩ := s.moves _ hy
  exact h (show Commute g y from Subgroup.mem_centralizer_iff.mp yc _ (Subgroup.mem_top _)).symm

private def uniform (D S : Set G) : Prop :=
  S ⊆ D ∧ ∀ t ∈ D, t ∉ S → ∀ x ∈ S, ∀ y ∈ S, Commute t x ↔ Commute t y

private def closePair (D : Set G) (x y : G) :=
  ∃ S : Set G, uniform D S ∧ S ≠ D ∧ x ∈ S ∧ y ∈ S

private lemma cut (S : Set G) (u : Prop) (hx : x ∈ D) (hy : y ∈ D)
    (xs : x ∈ S) (ys : y ∉ S) (h : ∀ a ∈ D, ∀ b ∈ D, a ∈ S → b ∉ S → (Commute a b ↔ u)) :
    False := by
  let f (a b : G) := ∀ g : G, R g a ∈ S ↔ R g b ∈ S
  have cf : Cong D f := by
    refine ⟨fun _ _ _ => Iff.rfl, fun _ _ e g => (e g).symm, fun _ _ _ e l g =>
      (e g).trans (l g), ?_⟩
    intro k a b _ _ e g
    rw [← comp, ← comp]; exact e _
  have choice : ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ¬ (Commute a b ↔ u) := by
    by_cases q : u
    · obtain ⟨z, hz, m⟩ := s.mover hx s.generate
      exact ⟨x, hx, z, hz, fun eq => m (by rw [eq]), fun p => m (p.mpr q)⟩
    obtain ⟨a, ha, b, hb, c, ne⟩ := s.edge
    exact ⟨a, ha, b, hb, ne, fun p => q (p.mp c)⟩
  obtain ⟨a, ha, b, hb, ne, d⟩ := choice
  have e : f a b := by
    intro g
    constructor
    · intro l
      by_contra m
      exact d ((commute g a b).symm.trans (h _ (s.mem _ ha) _ (s.mem _ hb) l m))
    · intro l
      by_contra m
      apply d
      exact (show Commute a b ↔ Commute b a from ⟨Commute.symm, Commute.symm⟩).trans
        ((commute g b a).symm.trans (h _ (s.mem _ hb) _ (s.mem _ ha) l m))
  have k := s.primitive cf ha hb ne e hx hy 1
  simp only [R, one_mul, inv_one, mul_one] at k
  exact ys (k.mp xs)

private lemma union {S T : Set G} (hs : uniform D S) (ht : uniform D T)
    (ns : S ≠ D) (nt : T ≠ D) (sy : y ∈ S) (ty : y ∈ T) :
    uniform D (S ∪ T) ∧ S ∪ T ≠ D := by
  constructor
  · refine ⟨Set.union_subset hs.1 ht.1, ?_⟩
    intro u hu nu v hv w hw
    have link (a : G) (m : a ∈ S ∪ T) : Commute u a ↔ Commute u y := by
      rcases m with m | m
      · exact hs.2 _ hu (fun h => nu (Or.inl h)) _ m _ sy
      · exact ht.2 _ hu (fun h => nu (Or.inr h)) _ m _ ty
    exact (link v hv).trans (link w hw).symm
  intro all
  obtain ⟨u, hu, us⟩ := Set.not_subset.mp (fun e => ns (Set.Subset.antisymm hs.1 e))
  obtain ⟨v, hv, vt⟩ := Set.not_subset.mp (fun e => nt (Set.Subset.antisymm ht.1 e))
  have vs := (show v ∈ S ∪ T from all.symm ▸ hv).resolve_right vt
  have ut := (show u ∈ S ∪ T from all.symm ▸ hu).resolve_left us
  apply s.cut S (Commute v u) hv hu vs us
  intro a _ b hb ha nb
  have bt := (show b ∈ S ∪ T from all.symm ▸ hb).resolve_left nb
  exact (show Commute a b ↔ Commute b a from ⟨Commute.symm, Commute.symm⟩).trans
    ((hs.2 _ hb nb a ha v vs).trans ((show Commute b v ↔ Commute v b from
      ⟨Commute.symm, Commute.symm⟩).trans (ht.2 v hv vt b bt u ut)))

private lemma no_module (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) (link : closePair D a b) :
    False := by
  have c : Cong D (closePair D) := by
    constructor
    · intro x hx
      obtain ⟨y, hy, m⟩ := s.mover hx s.generate
      refine ⟨{x}, ⟨Set.singleton_subset_iff.mpr hx, ?_⟩, ?_, rfl, rfl⟩
      · intro t _ _ z hz u hu
        rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hu]
      · intro eq
        have yx : y = x := Set.mem_singleton_iff.mp (eq.symm ▸ hy)
        exact m (by rw [yx])
    · rintro x y _ _ ⟨S, h, n, hx, hy⟩
      exact ⟨S, h, n, hy, hx⟩
    · rintro x y z _ _ _ ⟨S, h, m, sx, sy⟩ ⟨T, k, n, ty, tz⟩
      have u := s.union h k m n sy ty
      exact ⟨_, u.1, u.2, Or.inl sx, Or.inr tz⟩
    · rintro g x y hx hy ⟨S, h, n, sx, sy⟩
      let T := {v | v ∈ D ∧ R g⁻¹ v ∈ S}
      refine ⟨T, ⟨fun _ e => e.1, ?_⟩, ?_, ⟨s.mem _ hx, by rwa [back]⟩,
        ⟨s.mem _ hy, by rwa [back]⟩⟩
      · intro t ht nt a ma b mb
        have e := h.2 _ (s.mem g⁻¹ ht) (fun m => nt ⟨ht, m⟩) _ ma.2 _ mb.2
        rwa [commute, commute] at e
      · intro e
        apply n
        apply Set.Subset.antisymm h.1
        intro u hu
        have m : R g u ∈ T := e.symm ▸ s.mem _ hu
        exact (back g u) ▸ m.2
  have cover (S : Set G) (fs : S.Finite) (sub : S ⊆ D) :
      ∃ T : Set G, uniform D T ∧ T ≠ D ∧ a ∈ T ∧ S ⊆ T := by
    induction S, fs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨T, h, n, m, _⟩ := link
      exact ⟨T, h, n, m, Set.empty_subset _⟩
    | @insert x S _ _ ih =>
      obtain ⟨T, h, n, m, subT⟩ := ih ((Set.subset_insert x S).trans sub)
      obtain ⟨U, k, l, r, v⟩ := s.primitive c ha hb ne link ha (sub (Set.mem_insert x S))
      have p := s.union h k n l m r
      exact ⟨_, p.1, p.2, Or.inl m, Set.insert_subset (Or.inr v) (fun u hu => Or.inl (subT hu))⟩
  obtain ⟨S, fs, sub, gen⟩ := s.supports
  obtain ⟨T, h, n, m, subT⟩ := cover S fs sub
  obtain ⟨z, hz, nz⟩ := Set.not_subset.mp (fun e => n (Set.Subset.antisymm h.1 e))
  apply s.cut T False ha hz m nz
  intro x _ y hy xt yt
  obtain ⟨k, hk, nk⟩ := s.mover hy gen
  exact iff_false_intro (fun z => nk ((h.2 _ hy yt x xt k (subT hk)).mp z.symm))

private def central (K : Set G) (x : G) := ∀ k ∈ K, Commute x k

private def keeps (K : Set G) (x : G) := ∀ k ∈ K, R x k ∈ K

omit s in
private lemma central_keeps {K : Set G} (h : central K x) : keeps K x := by
  intro k hk
  rwa [(fixed _ _).mpr (h k hk)]

omit s in
private lemma reflect (a x y : G) : R a (R x y) = R (R a x) (R a y) := by
  simp [R, mul_assoc]

private lemma carried {K : Set G} (hx : x ∈ D) (h : keeps K x) (m : central K y) :
    central K (R x y) := by
  intro k hk
  rw [← commute x (R x y) k, s.twice hx]
  exact m _ (h _ hk)

/- A nonempty set of points normalized by every point commuting with `a` cannot
have two noncommuting points in its centralizer, one of them `a`. -/
public theorem centralizerObstruction (ha : a ∈ D) (hb : b ∈ D) (n : ¬ Commute a b)
    {K : Set G} (sub : K ⊆ D) (ne : K.Nonempty)
    (ca : ∀ k ∈ K, Commute a k) (cb : ∀ k ∈ K, Commute b k)
    (inv : ∀ t ∈ D, Commute t a → ∀ k ∈ K, t * k * t⁻¹ ∈ K) : False := by
  let S := {u | u ∈ D ∧ central K u ∧ ∀ t ∈ D, Commute t u → keeps K t}
  have ma : a ∈ S := ⟨ha, ca, inv⟩
  have move {x y : G} (hx : x ∈ S) (hy : y ∈ D) (cy : central K y) : R y x ∈ S := by
    refine ⟨s.mem _ hx.1, s.carried hy (central_keeps cy) hx.2.1, ?_⟩
    intro t ht h k hk
    have q := (commute y t (R y x)).mpr h
    rw [s.twice hy] at q
    have w := hx.2.2 _ (s.mem y ht) q k hk
    rw [← s.twice hy k, ← reflect] at w
    have a := central_keeps cy _ w
    rwa [s.twice hy, (fixed _ _).mpr (cy _ hk)] at a
  have join {x y : G} (hx : x ∈ S) (hy : y ∈ D) (cy : central K y) (m : ¬ Commute x y) :
      y ∈ S := by
    have p := move (move hx hy cy) hx.1 hx.2.1
    rwa [← s.swap hx.1 hy m, s.twice hx.1] at p
  have extreme {t x : G} (ht : t ∈ D) (hx : x ∈ S) (kt : keeps K t) (n : ¬ Commute t x) :
      t ∈ S := by
    have v := s.carried ht kt hx.2.1
    rw [s.swap ht hx.1 n] at v
    have c := s.carried hx.1 (central_keeps hx.2.1) v
    rw [s.twice hx.1] at c
    exact join hx ht c (fun m => n m.symm)
  have uni : uniform D S := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro t ht nt x hx y hy
    exact ⟨fun c => by_contra (fun l => nt (extreme ht hy (hx.2.2 _ ht c) l)),
      fun c => by_contra (fun l => nt (extreme ht hx (hy.2.2 _ ht c) l))⟩
  have proper : S ≠ D := by
    intro eq
    obtain ⟨k, hk⟩ := ne
    obtain ⟨z, hz, m⟩ := s.mover (sub hk) s.generate
    exact m ((show z ∈ S from eq.symm ▸ hz).2.1 k hk).symm
  exact s.no_module ha hb (fun h => n (by rw [h])) ⟨_, uni, proper, ma, join ma hb cb n⟩

/- Every common commuting point of a noncommuting pair is moved by some point
commuting with the first but not the second. -/
public theorem separatingWitness (ha : a ∈ D) (hb : b ∈ D) (n : ¬ Commute a b)
    (hx : x ∈ D) (ca : Commute a x) (cb : Commute b x) :
    ∃ t ∈ D, Commute t a ∧ ¬ Commute t b ∧ ¬ Commute t x := by
  by_contra! bad
  let K := {k | k ∈ D ∧ Commute a k ∧ Commute b k ∧
    ∀ t ∈ D, Commute t a → ¬ Commute t b → Commute t k}
  have mx : x ∈ K := ⟨hx, ca, cb, bad⟩
  apply s.centralizerObstruction ha hb n (K := K) (fun _ h => h.1) ⟨x, mx⟩
    (fun _ h => h.2.1) (fun _ h => h.2.2.1)
  intro t ht ta k hk
  change R t k ∈ K
  by_cases tb : Commute t b
  · refine ⟨s.mem _ hk.1, ?_, ?_, ?_⟩
    · rw [← commute t a (R t k), s.twice ht, (fixed _ _).mpr ta]; exact hk.2.1
    · rw [← commute t b (R t k), s.twice ht, (fixed _ _).mpr tb]; exact hk.2.2.1
    intro u hu ua ub
    rw [← commute t u (R t k), s.twice ht]
    apply hk.2.2.2 _ (s.mem t hu)
    · rw [← commute t (R t u) a, s.twice ht, (fixed _ _).mpr ta]; exact ua
    · rw [← commute t (R t u) b, s.twice ht, (fixed _ _).mpr tb]; exact ub
  rwa [(fixed _ _).mpr (hk.2.2.2 t ht ta tb)]

private lemma path (hx : x ∈ D) (hy : y ∈ D) {k h : G} (hk : k ∈ D) (hh : h ∈ D)
    (xh : Commute x h) (kh : Commute k h) (yk : Commute y k)
    (kx : ¬ Commute k x) (xy : ¬ Commute x y) (yh : ¬ Commute y h) :
    ∃ z ∈ D, Commute x z ∧ Commute y z := by
  let m := R y h
  let u := R x m
  have mm : m ∈ D := s.mem _ hh
  have mu : u ∈ D := s.mem _ mm
  have km : Commute k m := by
    unfold m
    rw [← commute y k (R y h), (fixed _ _).mpr yk, s.twice hy]
    exact kh
  have xm : ¬ Commute x m := by
    unfold m
    rw [s.swap hy hh yh, ← commute h x (R h y), (fixed _ _).mpr xh.symm, s.twice hh]
    exact xy
  have um : u = R m x := s.swap hx mm xm
  have yu : Commute y u := by
    have w : R m y = h := by
      unfold m
      rw [← s.swap hy (s.mem y hh) (fun e => yh (by
        rw [← commute y y h, (fixed _ _).mpr (Commute.refl _)]; exact e)), s.twice hy]
    rw [um, ← commute m y (R m x), w, s.twice mm]
    exact xh.symm
  have ku : ¬ Commute k u := by
    rw [um, ← commute m k (R m x), (fixed _ _).mpr km.symm, s.twice mm]
    exact kx
  refine ⟨R k u, s.mem k mu, ?_, ?_⟩
  · have a : R u x = m := by
      have n : ¬ Commute x u := by
        unfold u
        rw [← commute x x (R x m), (fixed _ _).mpr (Commute.refl _), s.twice hx]
        exact xm
      rw [← s.swap hx mu n]
      exact s.twice hx _
    rw [s.swap hk mu ku, ← commute u x (R u k), a, s.twice mu]
    exact km.symm
  rw [← commute k y (R k u), (fixed _ _).mpr yk.symm, s.twice hk]
  exact yu

/- Any two points have a common commuting point, possibly an endpoint for a
commuting pair. -/
public theorem common (hx : x ∈ D) (hy : y ∈ D) : ∃ z ∈ D, Commute x z ∧ Commute y z := by
  let S := {a | ∃ z ∈ D, Commute x z ∧ Commute a z}
  have xs : x ∈ S := ⟨x, hx, Commute.refl _, Commute.refl _⟩
  by_contra no
  apply s.cut S False hx hy xs no
  intro k hk b hb ks bn
  apply iff_false_intro
  intro kb
  obtain ⟨h, hh, xh, kh⟩ := ks
  have xb : ¬ Commute x b := fun c => bn ⟨x, hx, Commute.refl _, c.symm⟩
  have kx : ¬ Commute k x := fun c => bn ⟨k, hk, c.symm, kb.symm⟩
  have bh : ¬ Commute b h := fun c => bn ⟨h, hh, xh, c⟩
  exact bn (s.path hx hb hk hh xh kh kb.symm kx xb bh)

private def diff (D : Set G) (x y : G) := {t | t ∈ D ∧ ¬ (Commute x t ↔ Commute y t)}

/- In an infinite reduced system, ambient commuting neighbourhoods of two
distinct points differ in infinitely many places. -/
public theorem infiniteDifference (inf : D.Infinite) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) :
    {t | t ∈ D ∧ ¬ (Commute a t ↔ Commute b t)}.Infinite := by
  let f (x y : G) := (diff D x y).Finite
  have c : Cong D f := by
    constructor
    · intro x _
      simp [f, diff]
    · intro x y _ _ h
      exact Set.Finite.subset h fun t ht => ⟨ht.1, fun e => ht.2 e.symm⟩
    · intro x y z _ _ _ h k
      apply ((show Set.Finite _ from h).union k).subset
      intro t m
      by_cases q : Commute x t ↔ Commute y t
      · exact Or.inr ⟨m.1, fun w => m.2 (q.trans w)⟩
      exact Or.inl ⟨m.1, q⟩
    · intro g x y _ _ h
      apply (Set.Finite.image (R g) h).subset
      intro t m
      refine ⟨R g⁻¹ t, ⟨s.mem _ m.1, ?_⟩, undo g t⟩
      intro eq
      apply m.2
      rwa [shift, shift]
  intro d
  obtain ⟨S, fs, sub, gen⟩ := s.supports
  have fin (x : G) (hx : x ∈ D) : {t | t ∈ D ∧ Commute x t}.Finite := by
    have h : (⋃ y ∈ S, diff D x y).Finite := fs.biUnion (fun _ hy =>
      s.primitive c ha hb ne d hx (sub hy))
    apply h.subset
    intro t ht
    obtain ⟨y, hy, n⟩ := s.mover ht.1 gen
    exact Set.mem_biUnion hy ⟨ht.1, fun e => n (e.mp ht.2).symm⟩
  apply inf
  apply ((fin a ha).biUnion (fun x hx => fin x hx.1)).subset
  intro t ht
  obtain ⟨z, hz, az, tz⟩ := s.common ha ht
  exact Set.mem_biUnion (show z ∈ {u | u ∈ D ∧ Commute a u} from ⟨hz, az⟩) ⟨ht, tz.symm⟩

end Reduced

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
