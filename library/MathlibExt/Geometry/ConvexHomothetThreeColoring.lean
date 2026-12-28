/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Proper 3-coloring for homothets of a planar convex set

We give a counterexample using a lens bounded by two parabolic arcs, rather than a disk.
In a branching construction, follow a path in one designated color. Either it reaches
length `m`, or a whole set of siblings lacks this color. The construction is used twice:

* With two colors, realize paths and sibling sets by subgraphs of quadratic polynomials.
  Reflecting the abscissas of the siblings gives each path a private place to grow.
* With three colors, put a copy of the first construction at each branching. The top
  arcs of lenses pick out paths, and the bottom arcs of smaller lenses recover the
  quadratic tests on siblings. Thus even in the second case there is a monochromatic range.

The lens is `x² < 1 + y` and `x² < 1 - y`. All placements are made before seeing the
coloring. At each branching we leave a small patch about a point of each new top arc,
above the competing top arcs and outside all the sibling ranges. The construction can
continue independently in each patch: `Fan.force` adds the other patches to the compact
set that subsequent ranges must avoid. In both games the scale can be made arbitrarily
small, by strict inequalities at the limiting configuration and compactness (`small_on`).
-/

@[expose] public section

namespace MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

/-- Points of the real Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A homothet of `D` with displacement `a` and ratio `r`: the image of `D`
under `x ↦ a + r • x`. Rotations are not allowed. -/
def homothet (D : Set Point) (a : Point) (r : ℝ) : Set Point :=
  (fun x ↦ a + r • x) '' D

/-- Keszegh–Pálvölgyi conjecture for homothets of an arbitrary planar convex
set: for every convex set `D` in the plane — with no boundedness, compactness,
openness, nonempty-interior, or general-position hypotheses — there is a
threshold `m`, depending only on `D`,
such that every finite point set admits a (not necessarily surjective)
3-coloring with no monochromatic homothet copy of `D` containing at least `m`
of its points. The intersection is finite as a subset of `S`, so `ncard`
counts its points. The source proves the polygon case and leaves the arbitrary-convex-set case,
including disks, open; see the entry metadata for its later resolution. -/
def conjecture : Prop :=
  ∀ D : Set Point, Convex ℝ D →
    ∃ m : ℕ, 0 < m ∧
      ∀ S : Finset Point, ∃ color : S → Fin 3, ∀ a r, 0 < r →
        m ≤ ((S : Set Point) ∩ homothet D a r).ncard →
          ∃ x : S, ∃ y : S,
            (x : Point) ∈ homothet D a r ∧ (y : Point) ∈ homothet D a r ∧
              color x ≠ color y

end MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

end

namespace MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

open Filter Set Topology
noncomputable section

abbrev Site := ℝ × ℝ
abbrev Color := Fin 3

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (f : Quad) (x : ℝ) := f.a * x ^ 2 + f.b * x + f.c

def Quad.graph (f : Quad) (x : ℝ) : Site := (x, f.eval x)

-- The compact set K accounts for points in other branches, even those not yet placed.
def Wins (R : Set Site → Prop) (m : ℕ) (s : Finset Site) (c : Site → Color) (K : Set Site) :=
  ∃ E, R E ∧ Disjoint E K ∧ (∃ w : Finset Site, w.card = m ∧ ↑w ⊆ (s : Set Site) ∩ E) ∧
    ∃ d, ∀ q ∈ s, q ∈ E → c q = d

lemma Wins.enlarge {R m s c K} (h : Wins R m s c K) {s' : Finset Site} {K' : Set Site}
    (hs : s ⊆ s') (he : ∀ q ∈ s', q ∈ s ∨ q ∈ K) (hk : K' ⊆ K) : Wins R m s' c K' := by
  obtain ⟨E, hE, hd, ⟨w, hw, hw'⟩, d, hc⟩ := h
  refine ⟨E, hE, hd.mono_right hk, ⟨w, hw, fun q hq ↦ ⟨hs (hw' hq).1, (hw' hq).2⟩⟩,
    d, fun q hq hq' ↦ hc q ((he q hq).resolve_right ?_) hq'⟩
  exact fun hqK ↦ Set.disjoint_left.mp hd hq' hqK

structure Rules where
  range : Set Site → Prop
  valid : Quad → ℝ → Finset Site → Prop
  finish : ∀ {f t p}, valid f t p → ∃ E, range E ∧ ↑p ⊆ E ∧ ∀ q ∈ E, q.2 ≤ f.eval q.1

-- A path p under a quadratic, with room in U to extend it at abscissa t.
structure Position (r : Rules) where
  p : Finset Site
  f : Quad
  t : ℝ
  K : Set Site
  U : Set Site
  valid : r.valid f t p
  compact : IsCompact K
  outside : ∀ q ∈ K, f.eval q.1 < q.2
  room : IsOpen U
  pivot : f.graph t ∈ U
  fresh : ∀ q ∈ U, ∀ z ∈ K ∪ (p : Set Site), q.1 ≠ z.1

-- A fan of extensions: v i is the new vertex, g i the new quadratic, u i the next
-- abscissa. The open set V protects the side ranges witnessing a win on siblings.
structure Fan {r : Rules} (s : Position r) (m : ℕ) (L : Set Color) (b : Color)
    (ι : Type) [Fintype ι] where
  v : ι → Site
  g : ι → Quad
  u : ι → ℝ
  V : Set Site
  room : IsOpen V
  mem : ∀ i, v i ∈ s.U
  inj : Function.Injective fun i ↦ (v i).1
  next : ∀ i, r.valid (g i) (u i) (insert (v i) s.p)
  outside : ∀ i, ∀ q ∈ s.K, (g i).eval q.1 < q.2
  single : ∀ i j, i ≠ j → (g i).eval (v j).1 < (v j).2
  pivot : ∀ i, (g i).graph (u i) ∈ s.U ∩ V
  gap : ∀ i j, u i ≠ (v j).1
  lead : ∀ i j, i ≠ j → (g j).eval (u i) < (g i).eval (u i)
  side : ∀ c : Site → Color, (∀ i, c (v i) ∈ L) → (∀ i, c (v i) ≠ b) →
    Wins r.range m (Finset.univ.image v) c (s.K ∪ (s.p : Set Site) ∪ V)

variable {r : Rules} {s : Position r} {m : ℕ} {L : Set Color} {b : Color}
  {ι : Type} [Fintype ι]

-- Keep the horizontal projections of distinct patches disjoint as well. This lets us
-- use the resulting two-color configuration as a set of siblings in the second game.
lemma Fan.patches (a : Fan s m L b ι) :
    ∃ W : ι → Set Site, (∀ i, IsCompact (W i)) ∧
      (∀ i, (a.g i).graph (a.u i) ∈ interior (W i)) ∧
      (∀ i, ∀ q ∈ W i, q ∈ s.U ∩ a.V ∧ (∀ j, q.1 ≠ (a.v j).1) ∧
        ∀ j, i ≠ j → (a.g j).eval q.1 < q.2) ∧
      (∀ i j, i ≠ j → ∀ q ∈ W i, ∀ z ∈ W j, q.1 ≠ z.1) := by
  let D (i : ι) : Set Site := {q | q ∈ s.U ∩ a.V ∧ (∀ j, q.1 ≠ (a.v j).1) ∧
    ∀ j, i ≠ j → (a.g j).eval q.1 < q.2 ∧ dist q.1 (a.u i) < dist q.1 (a.u j)}
  have hD (i) : IsOpen (D i) := by
    simp only [D, Set.ofPred_and, Set.ofPred_mem_eq, Set.ofPred_forall]
    refine (s.room.inter a.room).inter (IsOpen.inter (isOpen_iInter_of_finite fun j ↦
      isOpen_ne_fun continuous_fst continuous_const) ?_)
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_
    exact (isOpen_lt (by unfold Quad.eval; fun_prop) continuous_snd).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hmem (i) : (a.g i).graph (a.u i) ∈ D i := by
    refine ⟨a.pivot i, a.gap i, fun j hij ↦ ⟨a.lead i j hij, ?_⟩⟩
    have hne : a.u i ≠ a.u j := by
      intro h
      have h₁ := a.lead i j hij
      rw [h] at h₁
      exact (a.lead j i hij.symm).not_ge h₁.le
    simpa only [Quad.graph, dist_self] using dist_pos.mpr hne
  choose W hW hw hw' using fun i ↦ exists_compact_subset (hD i) (hmem i)
  refine ⟨W, hW, hw, fun i q hq ↦ ⟨(hw' i hq).1, (hw' i hq).2.1,
    fun j hj ↦ ((hw' i hq).2.2 j hj).1⟩, fun i j hij q hq z hz h ↦ ?_⟩
  have ht := ((hw' i hq).2.2 j hij).2
  rw [h] at ht
  exact ht.not_ge ((hw' j hz).2.2 i hij.symm).2.le

def Forces (s : Position r) (m : ℕ) (L : Set Color) (b : Color) : Prop :=
  ∃ T : Finset Site, ↑T ⊆ s.U ∧ InjOn Prod.fst (T : Set Site) ∧
    ∀ c : Site → Color, (∀ q ∈ s.p, c q = b) → (∀ q ∈ T, c q ∈ L) →
      Wins r.range m (s.p ∪ T) c s.K

lemma Fan.force (a : Fan s m L b ι)
    (ih : ∀ s' : Position r, s'.p.card = s.p.card + 1 → Forces s' m L b) :
    Forces s m L b := by
  obtain ⟨W, hW, hw, hsub, hsep⟩ := a.patches
  let K (i : ι) := s.K ∪ ⋃ j : {j // i ≠ j}, insert (a.v j) (W j)
  have next (i) : ∃ T : Finset Site, ↑T ⊆ W i ∧ InjOn Prod.fst (T : Set Site) ∧
      ∀ c : Site → Color, (∀ q ∈ insert (a.v i) s.p, c q = b) → (∀ q ∈ T, c q ∈ L) →
        Wins r.range m (insert (a.v i) s.p ∪ T) c (K i) := by
    have hnew : a.v i ∉ s.p := fun h ↦ s.fresh _ (a.mem i) _ (Or.inr h) rfl
    let child : Position r := {
      p := insert (a.v i) s.p
      f := a.g i
      t := a.u i
      K := K i
      U := interior (W i)
      valid := a.next i
      compact := s.compact.union (isCompact_iUnion fun j ↦ (hW j).insert _)
      outside := by
        rintro q (hq | hq)
        · exact a.outside i q hq
        obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        rcases hj with rfl | hj
        · exact a.single i j j.property
        · exact (hsub j q hj).2.2 i j.property.symm
      room := isOpen_interior
      pivot := hw i
      fresh := by
        intro q hq z hz
        have hq' := interior_subset hq
        have h := s.fresh _ (hsub i q hq').1.1 z
        rcases hz with (hz | hz) | hz
        · exact h (Or.inl hz)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
          rcases hj with rfl | hj
          · exact (hsub i q hq').2.1 j
          · exact hsep i j j.property q hq' z hj
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (hsub i q hq').2.1 i
          · exact h (Or.inr hz) }
    obtain ⟨T, hT, hinj, hc⟩ := ih child (Finset.card_insert_of_notMem hnew)
    exact ⟨T, hT.trans interior_subset, hinj, hc⟩
  choose T ht hinj hwin using next
  let S := (Finset.univ.image a.v) ∪ Finset.univ.biUnion T
  have mem (q) : q ∈ S ↔ (∃ i, a.v i = q) ∨ ∃ i, q ∈ T i := by simp [S]
  have hv (i) := (mem _).mpr (Or.inl ⟨i, rfl⟩)
  have hT (i) : T i ⊆ S := fun _ h ↦ (mem _).mpr (Or.inr ⟨i, h⟩)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro q hq
    rcases (mem q).mp hq with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact a.mem i
    · exact (hsub i q (ht i hi)).1.1
  · intro q hq z hz he
    rcases (mem q).mp hq with ⟨i, rfl⟩ | ⟨i, hi⟩ <;>
      rcases (mem z).mp hz with ⟨j, rfl⟩ | ⟨j, hj⟩
    · exact congrArg a.v (a.inj he)
    · exact ((hsub j z (ht j hj)).2.1 i he.symm).elim
    · exact ((hsub i q (ht i hi)).2.1 j he).elim
    · by_cases h : i = j
      · subst j; exact hinj i hi hj he
      exact (hsep i j h q (ht i hi) z (ht j hj) he).elim
  intro c hp hL
  by_cases hb : ∃ i, c (a.v i) = b
  · obtain ⟨i, hi⟩ := hb
    have hw' := hwin i c (by simpa [hi] using hp) (fun q hq ↦ hL q (hT i hq))
    refine hw'.enlarge ?_ ?_ subset_union_left
    · simp only [Finset.union_subset_iff, Finset.insert_subset_iff]
      exact ⟨⟨Finset.mem_union_right _ (hv i), Finset.subset_union_left⟩,
        (hT i).trans Finset.subset_union_right⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_of_mem hq))
      rcases (mem q).mp hq with ⟨j, rfl⟩ | ⟨j, hj⟩
      · by_cases hij : i = j
        · subst j; exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_self ..))
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, Or.inl rfl⟩))
      · by_cases hij : i = j
        · subst j; exact Or.inl (Finset.mem_union_right _ hj)
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, Or.inr (ht j hj)⟩))
  · refine (a.side c (fun i ↦ hL _ (hv i)) (not_exists.mp hb)).enlarge
      (Finset.subset_union_left.trans Finset.subset_union_right) ?_
      (subset_union_left.trans subset_union_left)
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inr (Or.inl (Or.inr hq))
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inl hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    exact Or.inr (Or.inr (hsub i q (ht i hi)).1.2)

lemma force_of_fans (step : ∀ s : Position r, Nonempty (Fan s m L b ι))
    (n : ℕ) (s : Position r) (hn : s.p.card + n = m) : Forces s m L b := by
  induction n generalizing s with
  | zero =>
    obtain ⟨E, he, hp, ht⟩ := r.finish s.valid
    refine ⟨∅, by simp, by simp, fun c hc _ ↦ ?_⟩
    rw [Finset.union_empty]
    exact ⟨E, he, disjoint_left.mpr (fun q hq hk ↦ (s.outside q hk).not_ge (ht q hq)),
      ⟨s.p, hn, fun q hq ↦ ⟨hq, hp hq⟩⟩, b, fun q hq _ ↦ hc q hq⟩
  | succ n ih => exact (step s).some.force fun s' hs' ↦ ih s' (by omega)

lemma force_from_empty (step : ∀ s : Position r, Nonempty (Fan s m L b ι))
    (f : Quad) (hf : r.valid f 0 ∅) :
    ∃ S : Finset Site, InjOn Prod.fst (S : Set Site) ∧
      ∀ c : Site → Color, (∀ q ∈ S, c q ∈ L) → Wins r.range m S c ∅ := by
  let start : Position r := ⟨∅, f, 0, ∅, univ, hf, isCompact_empty, by simp,
    isOpen_univ, mem_univ _, by simp⟩
  obtain ⟨S, _, hi, hw⟩ := force_of_fans step m start (by simp [start])
  exact ⟨S, hi, by simpa [start] using hw⟩

-- Strict inequalities persist for small scale, uniformly on a compact set.
lemma small_on {K : Set Site} (hk : IsCompact K) (F G : ℝ → Site → ℝ)
    (hf : Continuous fun z : ℝ × Site ↦ F z.1 z.2)
    (hg : Continuous fun z : ℝ × Site ↦ G z.1 z.2)
    (h : ∀ q ∈ K, F 0 q < G 0 q) : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ K, F d q < G d q := by
  obtain ⟨U, V, ho, _, hu, hv, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hk (isOpen_lt hf hg)
      (by rintro ⟨d, q⟩ ⟨hd, hq⟩; change d = 0 at hd; subst d; exact h q hq)
  filter_upwards [ho.mem_nhds (hu (mem_singleton 0))] with d hd q hq
  exact hsub (a := (d, q)) ⟨hd, hv hq⟩

lemma small_lt (F G : ℝ → ℝ) (hf : Continuous F) (hg : Continuous G) (h : F 0 < G 0) :
    ∀ᶠ d in 𝓝 (0 : ℝ), F d < G d := hf.continuousAt.eventually_lt hg.continuousAt h

lemma small_mem {U : Set Site} (hu : IsOpen U) (F : ℝ → Site) (hf : Continuous F)
    (h : F 0 ∈ U) : ∀ᶠ d in 𝓝 (0 : ℝ), F d ∈ U := hf.continuousAt (hu.mem_nhds h)

lemma small_pos {P : ℝ → Prop} (h : ∀ᶠ d in 𝓝 (0 : ℝ), P d) : ∃ d, 0 < d ∧ P d :=
  ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

-- First game. For the child with parameter x, add the tangent to the square function
-- at x², evaluated on the squared horizontal displacement. It wins at both x and -x.
def caps : Rules where
  range E := ∃ f : Quad, E = {q | q.2 < f.eval q.1}
  valid f _ p := ∀ q ∈ p, q.2 < f.eval q.1
  finish := fun {f _ _} hp ↦ ⟨_, ⟨f, rfl⟩, fun q hq ↦ hp q hq, fun _ h ↦ h.le⟩

def reflected (f : Quad) (t d x : ℝ) : Quad :=
  ⟨f.a + 2 * d * x ^ 2, f.b - 4 * d * x ^ 2 * t,
    f.c + 2 * d * x ^ 2 * t ^ 2 - d ^ 3 * x ^ 4⟩

lemma reflected_eval (f : Quad) (t d x y : ℝ) :
    (reflected f t d x).eval (t + d * y) =
      f.eval (t + d * y) + d ^ 3 * (y ^ 4 - (x ^ 2 - y ^ 2) ^ 2) := by
  unfold reflected Quad.eval
  ring

-- A steep parabola contains all the new vertices, but not the reflected pivots.
lemma steep_cap (s : Position caps) (d A : ℝ) (hd : 0 < d) :
    caps.range {q | (q.1 - s.t) ^ 2 < d * (A * (q.1 - s.t) + s.f.eval q.1 - q.2)} := by
  refine ⟨⟨s.f.a - 1 / d, s.f.b + A + 2 * s.t / d, s.f.c - A * s.t - s.t ^ 2 / d⟩, ?_⟩
  ext q
  simp only [mem_ofPred_eq, Quad.eval]
  field_simp
  constructor <;> intro h <;> linarith only [h]

lemma cap_fan (m : ℕ) (s : Position caps) :
    Nonempty (Fan s m {k | k ≠ 0} 1 (Fin m)) := by
  let x (i : Fin m) : ℝ := i.val + 1
  let A : ℝ := m + 1
  have xpos (i) : 0 < x i := by unfold x; positivity
  have xlt (i) : x i < A := by unfold x A; exact_mod_cast Nat.add_lt_add_right i.isLt 1
  have xi : Function.Injective x := by
    intro i j e
    exact Fin.ext (by exact_mod_cast add_right_cancel e : i.val = j.val)
  have gap (i j) (hij : i ≠ j) : 0 < (x i ^ 2 - x j ^ 2) ^ 2 := by
    apply sq_pos_of_ne_zero
    have h := mt (@xi i j) hij
    exact sub_ne_zero.mpr (fun he ↦ h (by nlinarith [xpos i, xpos j]))
  let g (d : ℝ) (i) := reflected s.f s.t d (x i)
  let u (d : ℝ) (i) := s.t + d * (-x i)
  let v (d : ℝ) (i) : Site := (s.t + d * x i,
    s.f.eval (s.t + d * x i) + d ^ 3 * (x i ^ 4 - d))
  let B (d : ℝ) (q : Site) := d * (A * (q.1 - s.t) + s.f.eval q.1 - q.2)
  let H (q : Site) := (q.1 - s.t) ^ 2
  have avoid : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ s.K ∪ (s.p : Set Site), B d q < H q := by
    refine small_on (s.compact.union s.p.finite_toSet.isCompact) B (fun _ ↦ H)
      (by unfold B Quad.eval; fun_prop) (by unfold H; fun_prop) ?_
    intro q hq
    simpa [B, H, Quad.graph] using sq_pos_of_ne_zero (sub_ne_zero.mpr (s.fresh _ s.pivot q hq).symm)
  have good : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ i, v d i ∈ s.U ∧ (g d i).graph (u d i) ∈ s.U ∧
      (∀ q ∈ s.K, (g d i).eval q.1 < q.2) ∧ (∀ q ∈ s.p, q.2 < (g d i).eval q.1) ∧
      d ^ 2 * (x i ^ 4 - d) < A * x i - x i ^ 2 ∧
      ∀ j, i ≠ j → d < (x i ^ 2 - x j ^ 2) ^ 2 := by
    refine eventually_all.mpr fun i ↦ ?_
    refine (small_mem s.room (fun d ↦ v d i) (by unfold v Quad.eval; fun_prop)
      (by simpa [v, Quad.graph] using s.pivot)).and ?_
    refine (small_mem s.room (fun d ↦ (g d i).graph (u d i))
      (by unfold g reflected u Quad.graph Quad.eval; fun_prop)
      (by simpa [g, reflected, u, Quad.graph, Quad.eval] using s.pivot)).and ?_
    refine (small_on s.compact (fun d q ↦ (g d i).eval q.1) (fun _ q ↦ q.2)
      (by unfold g reflected Quad.eval; fun_prop) (by fun_prop)
      (by simpa [g, reflected, Quad.eval] using s.outside)).and ?_
    refine (small_on s.p.finite_toSet.isCompact (fun _ q ↦ q.2) (fun d q ↦ (g d i).eval q.1)
      (by fun_prop) (by unfold g reflected Quad.eval; fun_prop)
      (by simpa [g, reflected, Quad.eval] using
        (show ∀ q ∈ s.p, q.2 < s.f.eval q.1 from s.valid))).and ?_
    refine (small_lt (fun d ↦ d ^ 2 * (x i ^ 4 - d)) (fun _ ↦ A * x i - x i ^ 2)
      (by fun_prop) continuous_const (by nlinarith [xpos i, xlt i])).and ?_
    exact eventually_all.mpr fun j ↦ eventually_all.mpr fun h ↦
      small_lt id _ continuous_id continuous_const (gap i j h)
  obtain ⟨d, hd, hdK, hg⟩ := small_pos (avoid.and good)
  have hu (i j) : (g d j).eval (u d i) = s.f.eval (u d i) +
      d ^ 3 * (x i ^ 4 - (x j ^ 2 - x i ^ 2) ^ 2) := by
    simpa only [even_two.neg_pow, (show Even 4 by decide).neg_pow] using
      reflected_eval s.f s.t d (x j) (-x i)
  have hv : Function.Injective fun i ↦ (v d i).1 := fun _ _ h ↦
    xi (mul_left_cancel₀ hd.ne' (add_left_cancel h))
  refine ⟨⟨v d, g d, u d, {q | B d q < H q}, isOpen_lt (by unfold B Quad.eval; fun_prop)
    (by unfold H; fun_prop), fun i ↦ (hg i).1, hv, ?_, fun i ↦ (hg i).2.2.1,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp only [v, g, reflected_eval, sub_self, add_lt_add_iff_left]
      exact mul_lt_mul_of_pos_left (by linarith only [hd]) (by positivity)
    · exact (hg i).2.2.2.1 q hq
  · intro i j hij
    simp only [v, g, reflected_eval, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left ((hg i).2.2.2.2.2 j hij) _) (by positivity)
  · intro i
    refine ⟨(hg i).2.1, ?_⟩
    change d * (A * (u d i - s.t) + s.f.eval (u d i) - (g d i).eval (u d i)) <
      (u d i - s.t) ^ 2
    rw [hu]
    have hpos : 0 < d ^ 2 * (A * x i + x i ^ 2) := by
      have := xpos i
      unfold A
      positivity
    unfold u
    linarith only [hpos, show 0 ≤ d ^ 4 * x i ^ 4 by positivity]
  · intro i j e
    have he := mul_left_cancel₀ hd.ne' (add_left_cancel e : d * (-x i) = d * x j)
    linarith [xpos i, xpos j]
  · intro i j hij
    rw [hu, hu]
    linarith only [mul_pos (pow_pos hd 3) (gap j i hij.symm)]
  · intro c hc hb
    refine ⟨_, steep_cap s d A hd, disjoint_left.mpr ?_,
      ⟨Finset.univ.image (v d), ?_, fun q hq ↦ ⟨hq, ?_⟩⟩, 2, ?_⟩
    · rintro q hq (hk | hk)
      · exact (hdK q hk).not_ge hq.le
      · exact lt_asymm (show H q < B d q from hq) hk
    · rw [Finset.card_image_of_injective _ (fun i j h ↦ hv (congrArg Prod.fst h)),
        Finset.card_univ, Fintype.card_fin]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      simp only [mem_ofPred_eq, v]
      linarith only [mul_lt_mul_of_pos_left (hg i).2.2.2.2.1 (pow_pos hd 2)]
    · intro q hq _
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (show ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → k = 2 by decide) _ (hc i) (hb i)

-- Only finitely many quadratic tests are needed: choose one for each coloring.
lemma cap_configuration (m : ℕ) :
    ∃ S : Finset Site, InjOn Prod.fst (S : Set Site) ∧ ∃ J : Finset Quad,
      ∀ c : Site → Color, (∀ q ∈ S, c q ≠ 0) →
        Wins (fun E ↦ ∃ F ∈ J, E = {q | q.2 < F.eval q.1}) m S c ∅ := by
  classical
  obtain ⟨S, hinj, hw⟩ := force_from_empty (cap_fan m) ⟨0, 0, 0⟩ (by intro q hq; simp at hq)
  let C := {c : S → Color // ∀ i, c i ≠ 0}
  let extend (c : C) (q : Site) : Color := if h : q ∈ S then c.val ⟨q, h⟩ else 1
  have test (c : C) : ∃ F : Quad,
      Wins (fun E ↦ E = {q | q.2 < F.eval q.1}) m S (extend c) ∅ := by
    have hc (q) (hq : q ∈ S) : extend c q ≠ 0 := by
      simpa [extend, hq] using c.property ⟨q, hq⟩
    obtain ⟨E, ⟨F, he⟩, h⟩ := hw (extend c) hc
    exact ⟨F, E, he, h⟩
  choose F hf using test
  refine ⟨S, hinj, Finset.univ.image F, fun c hc ↦ ?_⟩
  let k : C := ⟨fun i ↦ c i, fun i ↦ hc _ i.property⟩
  obtain ⟨E, he, hd, hcard, j, hj⟩ := hf k
  exact ⟨E, ⟨F k, Finset.mem_image_of_mem _ (Finset.mem_univ k), he⟩, hd, hcard, j,
    fun q hq h ↦ by simpa [extend, hq, k] using hj q hq h⟩

-- Test x² < 1 ± y at ((kx + l)/d, (dky + v)/d²). This is a translation and a
-- common positive scaling by k/d. Clearing the denominators makes the limit at d = 0 easy.
def lensRange (E : Set Site) : Prop :=
  ∃ d k l v : ℝ, 0 < d ∧ 0 < k ∧
    E = {q | (k * q.1 + l) ^ 2 < d ^ 2 + (d * k * q.2 + v) ∧
      (k * q.1 + l) ^ 2 < d ^ 2 - (d * k * q.2 + v)}

def width (f : Quad) (x : ℝ) := 2 * (1 - (x - f.b / 2) ^ 2)

def lenses : Rules where
  range := lensRange
  valid f t p := f.a = -1 ∧ 0 < width f t ∧
    ∀ q ∈ p, q.2 < f.eval q.1 ∧ f.eval q.1 < q.2 + width f q.1
  finish := by
    rintro f _ p ⟨ha, _, hp⟩
    refine ⟨_, ⟨1, 1, -(f.b / 2), 1 - (f.b / 2) ^ 2 - f.c, one_pos, one_pos, rfl⟩, ?_, ?_⟩
    · intro q hq
      obtain ⟨h₁, h₂⟩ := hp q hq
      simp only [Quad.eval, ha, width] at h₁ h₂
      constructor <;> linarith only [h₁, h₂]
    · rintro q ⟨_, h⟩
      simp only [Quad.eval, ha]
      linarith only [h]

-- A sibling (x,y) is moved horizontally by d²x, and vertically from the old top
-- by d³x² - d⁴y. The new top uses the tangent to x² at x, with a small extra lift.
def place (f : Quad) (t d : ℝ) (p : Site) : Site :=
  (t + d ^ 2 * p.1, f.eval (t + d ^ 2 * p.1) + d ^ 3 * p.1 ^ 2 - d ^ 4 * p.2)

def tilt (f : Quad) (t d : ℝ) (p : Site) : Quad :=
  ⟨f.a, f.b + 2 * d * p.1, f.c - 2 * d * p.1 * t - d ^ 3 * p.1 ^ 2 + d ^ 4 * (1 - p.2)⟩

lemma tilt_eval (f : Quad) (t d : ℝ) (p : Site) (x : ℝ) :
    (tilt f t d p).eval (t + d ^ 2 * x) = f.eval (t + d ^ 2 * x) +
      d ^ 3 * (x ^ 2 - (x - p.1) ^ 2 + d * (1 - p.2)) := by
  unfold tilt Quad.eval
  ring

-- Reproduce a quadratic test F at the *bottom* of a small lens. The lower arc must
-- pass through the images of (x, F(x)) under `place`. Comparing quadratic and linear
-- coefficients gives `scale` and `slope`; `height_place` verifies the sign exactly.
def scale (f F : Quad) (d : ℝ) := 1 + d * (f.a - F.a)

def slope (f F : Quad) (t d : ℝ) := f.a * t + f.b / 2 - d ^ 2 * F.b / 2

def X (f F : Quad) (t d : ℝ) (q : Site) :=
  scale f F d * (q.1 - t) + d * slope f F t d

def Y (f F : Quad) (t d : ℝ) (q : Site) :=
  d * scale f F d * (q.2 - f.eval t + d ^ 4 * F.c) + (d * slope f F t d) ^ 2 -
    X f F t d q ^ 2

def bottom (f F : Quad) (t d : ℝ) : Set Site :=
  {q | 0 < Y f F t d q ∧ Y f F t d q < 2 * (d ^ 2 - X f F t d q ^ 2)}

lemma bottom_range (f F : Quad) (t d : ℝ) (hd : 0 < d) (hr : 0 < scale f F d) :
    lensRange (bottom f F t d) := by
  refine ⟨d, scale f F d, d * slope f F t d - scale f F d * t,
    d * scale f F d * (d ^ 4 * F.c - f.eval t) + (d * slope f F t d) ^ 2 - d ^ 2,
    hd, hr, ?_⟩
  ext q
  simp only [bottom, mem_ofPred_eq, Y, X]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

lemma height_eq (f F : Quad) (t d x z : ℝ) :
    Y f F t d (t + d ^ 2 * x, f.eval (t + d ^ 2 * x) + d ^ 3 * (x ^ 2 + z)) =
      scale f F d * d ^ 4 * (z + d * F.eval x) := by
  unfold Y X scale slope Quad.eval
  ring

lemma height_place (f F : Quad) (t d : ℝ) (p : Site) :
    Y f F t d (place f t d p) = scale f F d * d ^ 5 * (F.eval p.1 - p.2) := by
  have h : place f t d p = (t + d ^ 2 * p.1,
      f.eval (t + d ^ 2 * p.1) + d ^ 3 * (p.1 ^ 2 + -(d * p.2))) := by
    unfold place
    congr 1
    ring
  rw [h, height_eq]
  ring

variable (s₀ : Position lenses)

-- Displace the new pivot slightly from its sibling, while staying strictly nearer
-- to that sibling than to any other one.
lemma offsets {S : Finset Site} (hi : InjOn Prod.fst (S : Set Site)) :
    ∃ e : ℝ, 0 < e ∧ ∀ i j : S, i ≠ j → e ^ 2 < (i.val.1 + e - j.val.1) ^ 2 := by
  apply small_pos
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun h ↦ ?_
  have hne : i.val.1 ≠ j.val.1 := fun h' ↦ h (Subtype.ext (hi i.property j.property h'))
  exact small_lt (fun e ↦ e ^ 2) (fun e ↦ (i.val.1 + e - j.val.1) ^ 2)
    (by fun_prop) (by fun_prop) (by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

-- Old path vertices stay inside the tilted lens. The new vertex is exactly d⁴ below
-- its upper boundary, and the unused room between the arcs tends to a positive limit.
lemma tilt_good (p : Site) (w : ℝ) :
    ∀ᶠ d in 𝓝 (0 : ℝ),
      place s₀.f s₀.t d p ∈ s₀.U ∧
      (tilt s₀.f s₀.t d p).graph (s₀.t + d ^ 2 * w) ∈ s₀.U ∧
      (∀ q ∈ s₀.K, (tilt s₀.f s₀.t d p).eval q.1 < q.2) ∧
      (0 < d → lenses.valid (tilt s₀.f s₀.t d p) (s₀.t + d ^ 2 * w)
        (insert (place s₀.f s₀.t d p) s₀.p)) := by
  obtain ⟨ha, hw, hp⟩ := s₀.valid
  let g (d) := tilt s₀.f s₀.t d p
  refine (small_mem s₀.room (fun d ↦ place s₀.f s₀.t d p)
    (by unfold place Quad.eval; fun_prop) (by simpa [place, Quad.graph] using s₀.pivot)).and ?_
  refine (small_mem s₀.room (fun d ↦ (g d).graph (s₀.t + d ^ 2 * w))
    (by unfold g tilt Quad.graph Quad.eval; fun_prop)
    (by simpa [g, tilt, Quad.graph, Quad.eval] using s₀.pivot)).and ?_
  refine (small_on s₀.compact (fun d q ↦ (g d).eval q.1) (fun _ q ↦ q.2)
    (by unfold g tilt Quad.eval; fun_prop) (by fun_prop)
    (by simpa [g, tilt, Quad.eval] using s₀.outside)).and ?_
  have old : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ s₀.p,
      q.2 < (g d).eval q.1 ∧ (g d).eval q.1 < q.2 + width (g d) q.1 := by
    refine (eventually_all_finite s₀.p.finite_toSet).mpr fun q hq ↦ ?_
    exact (small_lt (fun _ ↦ q.2) (fun d ↦ (g d).eval q.1) continuous_const
      (by unfold g tilt Quad.eval; fun_prop) (by simpa [g, tilt, Quad.eval] using (hp q hq).1)).and
      (small_lt (fun d ↦ (g d).eval q.1) (fun d ↦ q.2 + width (g d) q.1)
        (by unfold g tilt Quad.eval; fun_prop) (by unfold width g tilt; fun_prop)
        (by simpa [width, g, tilt, Quad.eval] using (hp q hq).2))
  filter_upwards [old, small_lt (fun _ ↦ 0) (fun d ↦ width (g d) (s₀.t + d ^ 2 * w))
    continuous_const (by unfold width g tilt; fun_prop) (by simpa [width, g, tilt] using hw),
    small_lt (fun d ↦ d ^ 4) (fun d ↦ width (g d) (s₀.t + d ^ 2 * p.1))
      (by fun_prop) (by unfold width g tilt; fun_prop) (by simpa [width, g, tilt] using hw)]
    with d h₁ h₂ h₃ hd
  refine ⟨ha, h₂, fun q hq ↦ ?_⟩
  rcases Finset.mem_insert.mp hq with rfl | hq
  · unfold g at h₃
    simp only [place, tilt_eval]
    constructor <;> linarith only [h₃, pow_pos hd 4]
  · exact h₁ q hq

lemma tilt_separates (p q : Site) (hne : p.1 ≠ q.1) (e : ℝ)
    (he : e ^ 2 < (p.1 + e - q.1) ^ 2) :
    ∀ᶠ d in 𝓝 (0 : ℝ), 0 < d →
      (tilt s₀.f s₀.t d p).eval (place s₀.f s₀.t d q).1 < (place s₀.f s₀.t d q).2 ∧
      (tilt s₀.f s₀.t d q).eval (s₀.t + d ^ 2 * (p.1 + e)) <
        (tilt s₀.f s₀.t d p).eval (s₀.t + d ^ 2 * (p.1 + e)) := by
  filter_upwards [small_lt (fun d ↦ d * (1 - p.2 + q.2)) (fun _ ↦ (q.1 - p.1) ^ 2)
    (by fun_prop) continuous_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)),
    small_lt (fun d ↦ e ^ 2 + d * (p.2 - q.2)) (fun _ ↦ (p.1 + e - q.1) ^ 2)
      (by fun_prop) continuous_const (by simpa using he)] with d h₁ h₂ hd
  simp only [place, tilt_eval]
  constructor
  · linarith only [mul_lt_mul_of_pos_left h₁ (pow_pos hd 3)]
  · linarith only [mul_lt_mul_of_pos_left h₂ (pow_pos hd 3)]

-- The finite set of tests on siblings is realized exactly. At a displaced pivot
-- the tangent deficit e² dominates the term of order d, so every test misses it.
lemma bottom_good (F : Quad) (p : Site) (e : ℝ) (he : 0 < e) :
    ∀ᶠ d in 𝓝 (0 : ℝ), 0 < d →
      (place s₀.f s₀.t d p ∈ bottom s₀.f F s₀.t d ↔ p.2 < F.eval p.1) ∧
      Y s₀.f F s₀.t d ((tilt s₀.f s₀.t d p).graph (s₀.t + d ^ 2 * (p.1 + e))) < 0 := by
  obtain ⟨ha, hw, _⟩ := s₀.valid
  let R := scale s₀.f F
  let Z (d) := R d * d * p.1 + slope s₀.f F s₀.t d
  have hw₀ : 0 < 2 * (1 - Z 0 ^ 2) := by
    unfold Z slope
    rw [ha]
    unfold width at hw
    linarith only [hw]
  filter_upwards [small_lt (fun _ ↦ 0) R continuous_const (by unfold R scale; fun_prop)
    (by simp [R, scale]),
    small_lt (fun d ↦ R d * d ^ 3 * (F.eval p.1 - p.2)) (fun d ↦ 2 * (1 - Z d ^ 2))
      (by unfold R scale; fun_prop) (by unfold Z R scale slope; fun_prop) (by simpa using hw₀),
    small_lt (fun d ↦ d * (1 - p.2 + F.eval (p.1 + e))) (fun _ ↦ e ^ 2)
      (by fun_prop) continuous_const (by simpa using pow_pos he 2)] with d hr h₁ h₂ hd
  have hx : X s₀.f F s₀.t d (place s₀.f s₀.t d p) = d * Z d := by
    unfold X place Z R
    ring
  change 0 < scale s₀.f F d at hr
  constructor
  · simp only [bottom, mem_ofPred_eq, height_place, hx]
    have hpos := mul_pos hr (pow_pos hd 5)
    rw [mul_pos_iff_of_pos_left hpos, sub_pos]
    unfold R at h₁
    exact and_iff_left (by linarith only [mul_lt_mul_of_pos_left h₁ (pow_pos hd 2)])
  · simp only [Quad.graph, tilt_eval]
    rw [show (p.1 + e) ^ 2 - (p.1 + e - p.1) ^ 2 + d * (1 - p.2) =
      (p.1 + e) ^ 2 + (-e ^ 2 + d * (1 - p.2)) by ring, height_eq]
    exact mul_neg_of_pos_of_neg (mul_pos hr (pow_pos hd 4)) (by linarith only [h₂])

lemma bottom_avoids (F : Quad) :
    ∀ᶠ d in 𝓝 (0 : ℝ), 0 < scale s₀.f F d ∧
      Disjoint (bottom s₀.f F s₀.t d) (s₀.K ∪ (s₀.p : Set Site)) := by
  refine (small_lt (fun _ ↦ 0) (scale s₀.f F) continuous_const
    (by unfold scale; fun_prop) (by simp [scale])).and ?_
  have h : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ s₀.K ∪ (s₀.p : Set Site), d ^ 2 < X s₀.f F s₀.t d q ^ 2 := by
    refine small_on (s₀.compact.union s₀.p.finite_toSet.isCompact) (fun d _ ↦ d ^ 2)
      (fun d q ↦ X s₀.f F s₀.t d q ^ 2) (by fun_prop) (by unfold X scale slope; fun_prop) ?_
    intro q hq
    simpa [X, scale, Quad.graph] using
      sq_pos_of_ne_zero (sub_ne_zero.mpr (s₀.fresh _ s₀.pivot q hq).symm)
  filter_upwards [h] with d hd
  exact disjoint_left.mpr fun q hq hk ↦ by linarith only [hd q hk, hq.1, hq.2]

lemma lens_fan {S : Finset Site} (hi : InjOn Prod.fst (S : Set Site)) {J : Finset Quad}
    (tests : ∀ c : Site → Color, (∀ q ∈ S, c q ≠ 0) →
      Wins (fun E ↦ ∃ F ∈ J, E = {q | q.2 < F.eval q.1}) m S c ∅) :
    Nonempty (Fan s₀ m univ 0 S) := by
  obtain ⟨e, he, hsep⟩ := offsets hi
  let w (i : S) := i.val.1 + e
  have hne {i j : S} (hij : i ≠ j) : i.val.1 ≠ j.val.1 :=
    fun h ↦ hij (Subtype.ext (hi i.property j.property h))
  obtain ⟨d, hd, htilt, hpair, havoid, hbottom⟩ := small_pos <|
    (eventually_all.mpr fun i : S ↦ tilt_good s₀ i.val (w i)).and <|
    (eventually_all.mpr fun i : S ↦ eventually_all.mpr fun j : S ↦
      eventually_all.mpr fun h : i ≠ j ↦
        tilt_separates s₀ i.val j.val (hne h) e (hsep i j h)).and <|
    (eventually_all.mpr fun F : J ↦ bottom_avoids s₀ F.val).and <|
    eventually_all.mpr fun F : J ↦ eventually_all.mpr fun i : S ↦ bottom_good s₀ F.val i.val e he
  let v := place s₀.f s₀.t d
  let g (i : S) := tilt s₀.f s₀.t d i.val
  let u (i : S) := s₀.t + d ^ 2 * w i
  let V : Set Site := {q | ∀ F : J, Y s₀.f F.val s₀.t d q < 0}
  have hv : InjOn v (S : Set Site) := by
    intro p hp q hq h
    exact hi hp hq (mul_left_cancel₀ (pow_ne_zero 2 hd.ne') (add_left_cancel (congrArg Prod.fst h)))
  refine ⟨⟨fun i ↦ v i.val, g, u, V, ?_, fun i ↦ (htilt i).1, ?_,
    fun i ↦ (htilt i).2.2.2 hd, fun i ↦ (htilt i).2.2.1,
    fun i j h ↦ (hpair i j h hd).1, fun i ↦ ⟨(htilt i).2.1, fun F ↦ (hbottom F i hd).2⟩,
    ?_, fun i j h ↦ (hpair i j h hd).2, ?_⟩⟩
  · simp only [V, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun F ↦ isOpen_lt (by unfold Y X; fun_prop) continuous_const
  · intro i j hij
    exact Subtype.ext (hi i.property j.property (mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
      (add_left_cancel hij)))
  · intro i j h
    have hx : i.val.1 + e = j.val.1 := mul_left_cancel₀ (pow_ne_zero 2 hd.ne') (add_left_cancel h)
    by_cases hij : i = j
    · subst j; linarith
    · have := hsep i j hij
      rw [hx, sub_self] at this
      nlinarith
  · intro c _ hc
    obtain ⟨_, ⟨F, hF, rfl⟩, _, ⟨T, hT, ht⟩, k, hk⟩ :=
      tests (c ∘ v) (fun q hq ↦ hc ⟨q, hq⟩)
    let j : J := ⟨F, hF⟩
    refine ⟨_, bottom_range s₀.f F s₀.t d hd (havoid j).1, disjoint_left.mpr ?_,
      ⟨T.image v, ?_, ?_⟩, k, ?_⟩
    · rintro q hq (hold | hV)
      · exact disjoint_left.mp (havoid j).2 hq hold
      · exact lt_asymm (show 0 < Y s₀.f F s₀.t d q from hq.1) (hV j)
    · rw [Finset.card_image_of_injOn (hv.mono fun _ h ↦ (ht h).1), hT]
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      let i : S := ⟨p, (ht hp).1⟩
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        (hbottom j i hd).1.mpr (ht hp).2⟩
    · intro q hq h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact hk i.val i.property ((hbottom j i hd).1.mp h)

lemma lens_configuration (m : ℕ) :
    ∃ S : Finset Site, ∀ c : Site → Color, Wins lensRange m S c ∅ := by
  obtain ⟨S, hi, J, tests⟩ := cap_configuration m
  obtain ⟨T, _, hT⟩ := force_from_empty (fun s ↦ lens_fan s hi tests) ⟨-1, 0, 0⟩
    (by refine ⟨rfl, ?_, by simp⟩; norm_num [width])
  exact ⟨T, fun c ↦ hT c fun _ _ ↦ mem_univ _⟩

-- Return to Euclidean coordinates and the original definition of homothets.
def point (p : Site) : Point := WithLp.toLp 2 ![p.1, p.2]

lemma point_injective : Function.Injective point := by
  intro p q h
  exact Prod.ext (congrArg (fun x : Point ↦ x 0) h) (congrArg (fun x : Point ↦ x 1) h)

def lens : Set Point := {p | p 0 ^ 2 < 1 + p 1 ∧ p 0 ^ 2 < 1 - p 1}

lemma lens_convex : Convex ℝ lens := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
  have h : (a * p 0 + b * q 0) ^ 2 ≤ a * p 0 ^ 2 + b * q 0 ^ 2 := by
    have h₁ := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0))
    linear_combination h₁ + (a * p 0 ^ 2 + b * q 0 ^ 2) * hab
  simp only [lens, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · apply h.trans_lt
    rcases ha.eq_or_lt with he | he
    · rw [← he] at hab ⊢; simp at hab; simpa [hab] using hq
    linarith only [mul_lt_mul_of_pos_left hp he, mul_le_mul_of_nonneg_left hq.le hb, hab]
  · apply h.trans_lt
    rcases ha.eq_or_lt with he | he
    · rw [← he] at hab ⊢; simp at hab; simpa [hab] using hq'
    linarith only [mul_lt_mul_of_pos_left hp' he, mul_le_mul_of_nonneg_left hq'.le hb, hab]

lemma lens_homothet {E : Set Site} (hE : lensRange E) :
    ∃ a r, 0 < r ∧ ∀ p, point p ∈ homothet lens a r ↔ p ∈ E := by
  obtain ⟨d, k, l, v, hd, hk, rfl⟩ := hE
  let a := point (-l / k, -v / (d * k))
  let r := d / k
  have hr : 0 < r := div_pos hd hk
  refine ⟨a, r, hr, fun p ↦ ?_⟩
  let z := point ((k * p.1 + l) / d, (d * k * p.2 + v) / d ^ 2)
  have hz : a + r • z = point p := by
    ext i
    fin_cases i <;> simp [a, r, point, z] <;> field_simp <;> ring
  have hm : point p ∈ homothet lens a r ↔ z ∈ lens := by
    constructor
    · rintro ⟨x, hx, he⟩
      have : x = z := (smul_right_injective Point hr.ne') (add_left_cancel (he.trans hz.symm))
      exact this ▸ hx
    · exact fun h ↦ ⟨z, h, hz⟩
  rw [hm]
  simp only [lens, z, point, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  field_simp

/--
Resolved false: Damasdi and Palvolgyi (Combinatorica 42 (2022), arXiv:2011.12187) proved that
for every m there is a finite planar point set such that every 3-coloring leaves a disk
containing exactly m points, all of one color; taking D a disk refutes the statement. The
polygon case (Keszegh-Palvolgyi) remains true. Source: G. Damasdi, D. Palvolgyi, Realizing an
m-uniform four-chromatic hypergraph with disks, Combinatorica 42 (2022) 1027-1048,
arXiv:2011.12187, https://arxiv.org/abs/2011.12187. Moved from
`OpenConjectures/Geometry/ConvexHomothetThreeColoring`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  classical
  intro h
  obtain ⟨m, _, hcolor⟩ := h lens lens_convex
  obtain ⟨S, hS⟩ := lens_configuration m
  let T := S.image point
  obtain ⟨c, hc⟩ := hcolor T
  let col (p : Site) := if hp : point p ∈ T then c ⟨point p, hp⟩ else 0
  obtain ⟨E, hE, _, ⟨w, hw, hw'⟩, k, hk⟩ := hS col
  obtain ⟨a, r, hr, hmem⟩ := lens_homothet hE
  have hsub : ↑(w.image point) ⊆ (T : Set Point) ∩ homothet lens a r := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Finset.mem_image_of_mem _ (hw' hp).1, (hmem p).mpr (hw' hp).2⟩
  have hm := ncard_le_ncard hsub (T.finite_toSet.inter_of_left _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ point_injective, hw] at hm
  have same (z : T) (hz : (z : Point) ∈ homothet lens a r) : c z = k := by
    obtain ⟨z, hzT⟩ := z
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzT
    simpa [col, hzT] using hk p hp ((hmem p).mp hz)
  obtain ⟨x, y, hx, hy, hne⟩ := hc a r hr hm
  exact hne ((same x hx).trans (same y hy).symm)

end

end MathlibExt.Geometry.ConvexHomothetThreeColoringWanted
