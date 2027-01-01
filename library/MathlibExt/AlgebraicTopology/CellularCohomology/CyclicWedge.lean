/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.RepresentationTheory.Rep.CyclicPermutation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cellular cochains on the cyclic cover of a circle–sphere wedge

For a sphere of dimension $k+2$ the cells are the polygon vertices and edges, and one
sphere cell above each vertex. Only the vertex-to-edge differential can be nonzero.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.G, Example 3G.2, printed p. 322.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace CyclicWedgeCover.Cellular

universe u

variable {V W : Type u} [AddCommGroup V] [AddCommGroup W]

-- In the upper degrees an empty index gives the zero group, and a singleton index gives V.
abbrev term (V : Type u) [AddCommGroup V] (k : ℕ) : ℕ → ModuleCat.{u} ℤ
  | 0 | 1 => ModuleCat.of ℤ V
  | j + 2 => ModuleCat.of ℤ (PLift (j = k) → V)

abbrev coboundary (k : ℕ) (δ : V →ₗ[ℤ] V) : (i : ℕ) → term V k i ⟶ term V k (i + 1)
  | 0 => ModuleCat.ofHom δ
  | _ + 1 => 0

abbrev model (k : ℕ) (δ : V →ₗ[ℤ] V) : CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  CochainComplex.of (term V k) (coboundary k δ) (fun j => by cases j <;> simp [coboundary])

private lemma d_apply (k : ℕ) (δ : V →ₗ[ℤ] V) (j : ℕ) (x : term V k j) :
    (model k δ).d j (j + 1) x = coboundary k δ j x :=
  ConcreteCategory.congr_hom (CochainComplex.of_d (term V k) (coboundary k δ) j) x

private def component (k : ℕ) (f : V →ₗ[ℤ] W) : (i : ℕ) → term V k i ⟶ term W k i
  | 0 | 1 => ModuleCat.ofHom f
  | _ + 2 => ModuleCat.ofHom (f.compLeft _)

private def cochainMap (k : ℕ) {a : V →ₗ[ℤ] V} {b : W →ₗ[ℤ] W} (f : V →ₗ[ℤ] W)
    (h : ∀ x, b (f x) = f (a x)) : model k a ⟶ model k b :=
  CochainComplex.ofHom (component k f) fun j => by
    rw [show (model k a).d j (j + 1) = _ from CochainComplex.of_d _ _ j,
      show (model k b).d j (j + 1) = _ from CochainComplex.of_d _ _ j]
    cases j with
    | zero => exact ModuleCat.hom_ext (LinearMap.ext h)
    | succ i => simp [coboundary]

variable (G : Type u) [AddCommGroup G] (n : ℕ) [NeZero n]

abbrev values := ZMod n → G

local notation "A₀" => Rep.trivial ℤ (Multiplicative (ZMod n)) G
local notation "χ₀" => MonoidHom.id (Multiplicative (ZMod n))

abbrev translate (a : ZMod n) : values G n →ₗ[ℤ] values G n :=
  (Rep.cyclicPermutation n χ₀ A₀).ρ (Multiplicative.ofAdd a)

/-- **Cellular coboundary around the covering polygon.** Label a vertex of an $n$-gon by
$i\in\mathbb Z/n$ and orient its outgoing edge from $i$ to $i+1$. For coefficients in an
abelian group, the coboundary of a vertex function $f$ on this edge is $f(i+1)-f(i)$.
This includes the closing edge and gives zero on the unique edge when $n=1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the polygonal circle in
the cover. The oriented coordinate formula is derived here. -/
def difference : values G n →ₗ[ℤ] values G n := translate G n 1 - LinearMap.id

omit [NeZero n] in
lemma difference_apply (f : values G n) (i : ZMod n) : difference G n f i = f (i + 1) - f i := by
  unfold difference; rfl

abbrev constant : G →ₗ[ℤ] values G n :=
  (Rep.cyclicPermutationDiagonal n χ₀ A₀).hom.toLinearMap

abbrev totalValue : values G n →ₗ[ℤ] G :=
  (Rep.cyclicPermutationAugmentation n χ₀ A₀).hom.toLinearMap

lemma total_apply (f : values G n) : totalValue G n f = ∑ i, f i := rfl

lemma total_const (g : G) : totalValue G n (constant G n g) = n • g :=
  congrArg (fun h : A₀ ⟶ A₀ => h.hom g)
    (Rep.cyclicPermutationDiagonal_comp_augmentation n χ₀ A₀)

private lemma total_translate (a : ZMod n) (f : values G n) :
    totalValue G n (translate G n a f) = totalValue G n f :=
  Rep.hom_comm_apply (Rep.cyclicPermutationAugmentation n χ₀ A₀)
    (Multiplicative.ofAdd a) f

private lemma total_diff (f : values G n) : totalValue G n (difference G n f) = 0 := by
  change totalValue G n (translate G n 1 f - f) = 0
  rw [map_sub, total_translate, sub_self]

private lemma total_range (f : values G n) : ∑ i ∈ Finset.range n, f (i : ZMod n) =
    totalValue G n f := by
  rw [total_apply, ← Fin.sum_univ_eq_sum_range]
  convert (ZMod.finEquiv n).toEquiv.sum_comp f using 2 with i
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => congr 1; exact Fin.ext <| Nat.mod_eq_of_lt i.isLt

private def partialValue (f : values G n) (i : ZMod n) : G :=
  ∑ j ∈ Finset.range i.val, f (j : ZMod n)

private lemma prefix_spec (f : values G n) (hf : totalValue G n f = 0) :
    difference G n (partialValue G n f) = f := by
  funext i; rw [difference_apply, sub_eq_iff_eq_add]; unfold partialValue
  have he : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by simp
  by_cases h : i.val + 1 < n
  · rw [he, ZMod.val_natCast_of_lt h, Finset.sum_range_succ, ZMod.natCast_zmod_val, add_comm]
  · have endpt : i.val + 1 = n := by have := i.val_lt; omega
    rw [he, endpt, ZMod.natCast_self, ZMod.val_zero, Finset.sum_range_zero]
    have eq := (total_range G n f).trans hf
    rw (occs := .pos [1]) [← endpt] at eq
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val, add_comm] at eq
    exact eq.symm

/-- **Coboundaries are exactly the edge functions of sum zero.** On the oriented $n$-gon
with coefficients in any abelian group, an edge function is a coboundary of a vertex
function if and only if its sum around the whole polygon vanishes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the circle summand. The
explicit description of its coboundaries is derived here. -/
theorem is_difference (f : values G n) : (∃ v, difference G n v = f) ↔ totalValue G n f = 0 :=
  ⟨fun ⟨v, hv⟩ => hv ▸ total_diff G n v, fun h => ⟨_, prefix_spec G n f h⟩⟩

omit [NeZero n] in
private lemma diff_zero (v : values G n) (hv : difference G n v = 0) : constant G n (v 0) = v := by
  have h (i : ZMod n) : v (i + 1) = v i := sub_eq_zero.mp (congrFun hv i)
  have t (j : ℤ) : v (j : ZMod n) = v 0 := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih => simpa only [Int.cast_add, Int.cast_one, h] using ih
    | pred j ih =>
      have e := h ((-(j : ℤ) - 1 : ℤ) : ZMod n)
      have q : ((-(j : ℤ) - 1 : ℤ) : ZMod n) + 1 = ((-(j : ℤ) : ℤ) : ZMod n) := by push_cast; ring
      rw [q] at e
      rw [← e]; exact ih
  funext i; obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i; exact (t j).symm

/-- **Cellular cochain complex of the sphere-decorated polygon.** In the $n$-sheet cover
of a circle wedged with a sphere of dimension $k+2$, the cellular cochains with coefficients
in an abelian group $G$ are functions on $\mathbb Z/n$ in degrees zero, one and
$k+2$, and vanish otherwise. Only the vertex-to-edge difference is nonzero in general;
the higher cell attaches at one vertex in each sheet.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322. The explicit cochain model
implements the described cells and attachments. -/
abbrev cover (k : ℕ) := model k (difference G n)

abbrev downstairs (k : ℕ) := model k (0 : G →ₗ[ℤ] G)

/-- **Pullback on the cellular cochains of the cyclic wedge cover.** In the marked cellular model,
each sheet projects its vertex, oriented edge and sphere cell to its counterpart downstairs.
Pullback therefore repeats the cell value on every sheet.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the cyclically permuted sphere
attachments. The cellwise diagonal in these coordinates is derived here. -/
def pull (k : ℕ) : downstairs G k ⟶ cover G n k :=
  cochainMap k (constant G n) fun g => funext fun _ => sub_self g

/-- **Deck action on cellular cochains of the cyclic wedge cover.** In the marked cellular model,
pullback by a deck rotation through $a$ sheets precomposes each cochain with $i\mapsto i+a$
on vertices, oriented edges and sphere cells. These rotations preserve the coboundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the cyclic permutation of the
spheres. The positive shift $i\mapsto i+a$ for pullback in these labels is derived here. -/
def rotation (k : ℕ) (a : ZMod n) : cover G n k ⟶ cover G n k :=
  cochainMap k (translate G n a) fun f => funext fun i => by
    change f (i + 1 + a) - _ = f (i + a + 1) - _
    rw [add_right_comm]; rfl

/-- **Cellular transfer from the decorated polygon.** For the cyclic $n$-sheet cover of a
circle wedged with a sphere of dimension at least two, summing the cochain values over
the lifts of each cell defines a cochain map from upstairs to downstairs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, transfer construction, printed p. 321, and Example 3G.2,
printed p. 322. The formula on these cellular models is derived here. -/
def transfer (k : ℕ) : cover G n k ⟶ downstairs G k :=
  cochainMap k (totalValue G n) fun f => (total_diff G n f).symm

section Coordinates

variable (k : ℕ) (δ : V →ₗ[ℤ] V)

private lemma vertex_closed (v : δ.ker) : (model k δ).d 0 1 v.val = 0 :=
  (d_apply k δ 0 v.val).trans v.property

private abbrev vertexClass := (model k δ).moduleCatHomologyClass (CochainComplex.next ℕ 0)
  δ.ker.subtype (vertex_closed k δ)

private def vertexEquiv : δ.ker ≃ₗ[ℤ] (model k δ).homology 0 :=
  LinearEquiv.ofBijective (vertexClass k δ) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x, hx⟩ := ((model k δ).moduleCatHomologyClass_eq_zero_iff _ _ _
      CochainComplex.prev_nat_zero v).mp hv
    apply Subtype.ext; exact hx.symm.trans (by rw [(model k δ).shape 0 0 (by decide)]; rfl), by
    apply (model k δ).moduleCatHomologyClass_surjective
    intro x hx; exact ⟨⟨x, (d_apply k δ 0 x).symm.trans hx⟩, rfl⟩⟩

private lemma positive_closed (i : ℕ) (v : term V k (i + 1)) :
    (model k δ).d (i + 1) (i + 1 + 1) v = 0 := d_apply k δ (i + 1) v

/-- **Class of an oriented edge cochain in the wedge model.** Consider the cochain model
with an abelian group $V$ on vertices and edges, a vertex-to-edge map $\delta$, and no
outgoing differential on edges. An edge value gives its class in first cohomology; two
such values give the same class exactly when their difference is a coboundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the two cellular models.
The class map for an arbitrary vertex-to-edge differential is derived here. -/
def edgeClass : V →ₗ[ℤ] (model k δ).homology 1 :=
  (model k δ).moduleCatHomologyClass (CochainComplex.next ℕ 1) LinearMap.id
    (positive_closed k δ 0)

private lemma edge_surj : Function.Surjective (edgeClass k δ) := by
  apply (model k δ).moduleCatHomologyClass_surjective; exact fun x _ => ⟨x, rfl⟩

lemma edgeClass_zero (v : V) : edgeClass k δ v = 0 ↔ ∃ w, δ w = v := by
  rw [edgeClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (CochainComplex.prev_nat_succ 0)]
  exact exists_congr fun w => by rw [d_apply]; rfl

private def edgeEquiv {B : Type u} [AddCommGroup B] (s : V →ₗ[ℤ] B) (hs : Function.Surjective s)
    (hk : ∀ v, (∃ w, δ w = v) ↔ s v = 0) : (model k δ).homology 1 ≃ₗ[ℤ] B :=
  ((edgeClass k δ).quotKerEquivOfSurjective (edge_surj k δ)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (Submodule.ext fun v => (edgeClass_zero k δ v).trans (hk v))).trans
      (s.quotKerEquivOfSurjective hs)

private lemma edgeEquiv_class {B : Type u} [AddCommGroup B] (s : V →ₗ[ℤ] B) (hs hk) (v : V) :
    edgeEquiv k δ s hs hk (edgeClass k δ v) = s v := by
  simp [edgeEquiv, LinearMap.quotKerEquivOfSurjective_symm_apply]

private def upperEquiv (j : ℕ) : (PLift (j = k) → V) ≃ₗ[ℤ] (model k δ).homology (j + 2) :=
  let f := (model k δ).moduleCatHomologyClass (CochainComplex.next ℕ (j + 2)) LinearMap.id
    (positive_closed k δ (j + 1))
  LinearEquiv.ofBijective f ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x, hx⟩ := ((model k δ).moduleCatHomologyClass_eq_zero_iff _ _ _
      (CochainComplex.prev_nat_succ (j+1)) v).mp hv
    exact hx.symm.trans (d_apply k δ (j+1) x), by
    apply (model k δ).moduleCatHomologyClass_surjective; exact fun x _ => ⟨x,rfl⟩⟩

/-- **Cohomology coordinates of the attached sphere cells.** In the wedge cochain model
with sphere dimension $k+2$, every assignment of values to the sphere cells represents a
cohomology class and there are no identifications between distinct assignments. Thus the
sphere value group is isomorphic to cohomology in this degree. The edge differential may
be arbitrary since it has neither source nor target in sphere degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for one sphere cell per sheet.
The statement about the common cochain model is derived here. -/
def sphereClass : V ≃ₗ[ℤ] (model k δ).homology (k + 2) :=
  letI : Unique (PLift (k = k)) := ⟨⟨⟨rfl⟩⟩, fun _ => Subsingleton.elim ..⟩
  (LinearEquiv.funUnique _ ℤ V).symm.trans (upperEquiv k δ k)

lemma other_vanishes {j : ℕ} (h : j ≠ k) (x : (model k δ).homology (j + 2)) : x = 0 := by
  obtain ⟨f, rfl⟩ := (upperEquiv k δ j).surjective x
  have hf : f = 0 := funext fun i => (h i.down).elim
  rw [hf, map_zero]

private lemma vertex_map {b : W →ₗ[ℤ] W} (f : V →ₗ[ℤ] W) (h) (v : δ.ker) (w : b.ker)
    (hw : f v = w.val) : homologyMap (cochainMap k f h) 0 (vertexEquiv k δ v) =
      vertexEquiv k b w := by
  let g : δ.ker →ₗ[ℤ] b.ker := f.restrict fun z hz => by change b (f z) = 0; rw [h, hz, map_zero]
  have e : g v = w := Subtype.ext hw
  rw [← e]
  exact homologyMap_moduleCatHomologyClass _ _ _ _ _ _ g (fun _ => rfl) v

private lemma edge_map {b : W →ₗ[ℤ] W} (f : V →ₗ[ℤ] W) (h) (v : V) :
    homologyMap (cochainMap k f h) 1 (edgeClass k δ v) = edgeClass k b (f v) :=
  homologyMap_moduleCatHomologyClass _ _ _ _ _ _ f (fun _ => rfl) v

private lemma sphere_map {b : W →ₗ[ℤ] W} (f : V →ₗ[ℤ] W) (h) (v : V) :
    homologyMap (cochainMap k f h) (k + 2) (sphereClass k δ v) = sphereClass k b (f v) :=
  homologyMap_moduleCatHomologyClass _ _ _ _ _ _ (f.compLeft (PLift (k = k))) (fun _ => rfl)
    (fun _ => v)

private def baseVertices : G ≃ₗ[ℤ] (0 : G →ₗ[ℤ] G).ker :=
  (LinearEquiv.ofTop _ LinearMap.ker_zero).symm

private def coverVertices : G ≃ₗ[ℤ] (difference G n).ker :=
  LinearEquiv.ofBijective ((constant G n).codRestrict _ (fun g => funext fun _ => sub_self g))
    ⟨fun _ _ h => congrFun (congrArg Subtype.val h) 0, fun v =>
      ⟨v.val 0, Subtype.ext (diff_zero G n v.val v.property)⟩⟩

def baseZero : G ≃ₗ[ℤ] (downstairs G k).homology 0 := (baseVertices G).trans (vertexEquiv k 0)

def coverZero : G ≃ₗ[ℤ] (cover G n k).homology 0 := (coverVertices G n).trans (vertexEquiv k _)

def baseOne : (downstairs G k).homology 1 ≃ₗ[ℤ] G :=
  edgeEquiv k 0 LinearMap.id Function.surjective_id (fun v => by simp [eq_comm])

private lemma total_surj : Function.Surjective (totalValue G n) := fun g =>
  ⟨Pi.single 0 g, by simp [total_apply, Pi.single_apply]⟩

/-- **First cohomology of the decorated covering circle.** For the cyclic polygon with one
sphere of dimension at least two attached at every vertex, summing the values of an edge
cochain around the oriented polygon identifies its first cellular cohomology with the
coefficient group $G$. A cochain equal to $g$ on just one edge represents $g$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for first cohomology of the
cover. The explicit sum coordinate is derived here. -/
def coverOne : (cover G n k).homology 1 ≃ₗ[ℤ] G :=
  edgeEquiv k (difference G n) (totalValue G n) (total_surj G n) (is_difference G n)

lemma coverOne_class (f : values G n) : coverOne G n k (edgeClass k (difference G n) f) =
    totalValue G n f := edgeEquiv_class ..

lemma baseOne_class (g : G) : baseOne G k (edgeClass k 0 g) = g := edgeEquiv_class ..

/-- **Pullback in the three degrees of the cyclic wedge cover.** In the marked cellular model of
the $n$-sheet cover, $n>0$, the sphere has dimension $k+2$. With abelian coefficients $G$,
pullback is the identity on constant vertex classes, multiplication by $+n$ on the oriented
circulation in degree one, and the diagonal $G\to G^{\mathbb Z/n}$ in sphere degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the degree-one image $nH^1$ and the
invariant sphere classes. The signed $+n$ and the cellwise diagonal in these marked
coordinates are derived here. -/
theorem pull_classes :
    (∀ g, homologyMap (pull G n k) 0 (baseZero G k g) = coverZero G n k g) ∧
    (∀ x, coverOne G n k (homologyMap (pull G n k) 1 x) = n • baseOne G k x) ∧
    (∀ g, homologyMap (pull G n k) (k + 2) (sphereClass k 0 g) =
      sphereClass k (difference G n) (constant G n g)) := by
  refine ⟨fun g => vertex_map k 0 (constant G n) _ (baseVertices G g) (coverVertices G n g) rfl,
    ?_, fun g => sphere_map k 0 (constant G n) _ g⟩
  intro x; obtain ⟨g, rfl⟩ := edge_surj k (0 : G →ₗ[ℤ] G) x
  rw [pull, edge_map k, coverOne_class, baseOne_class, total_const]

omit [NeZero n] in
/-- **Deck rotations on the cohomology of the decorated polygon.** In the marked cellular
model of the $n$-sheet cover of a circle wedged with an $s$-sphere, $s\ge2$, deck rotations
act trivially in degrees zero and one. In degree $s$, pullback by rotation through $a$ sheets
sends the function of sphere values $f$ to $i\mapsto f(i+a)$. This holds for every $n$,
including $n=0$, where the labels $\mathbb Z/0=\mathbb Z$ index the sheets of the infinite
cyclic cover; the finite cover of the source is the special case $n>0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the cyclic permutation and the
invariant cohomology groups. The positive shift on marked cohomology coordinates and the case
$n=0$ are derived here. -/
theorem rotation_classes (a : ZMod n) :
    (∀ x, homologyMap (rotation G n k a) 0 x = x) ∧
    (∀ x, homologyMap (rotation G n k a) 1 x = x) ∧
    (∀ f, homologyMap (rotation G n k a) (k + 2) (sphereClass k (difference G n) f) =
      sphereClass k (difference G n) (translate G n a f)) := by
  refine ⟨?_, ?_, fun f => sphere_map k _ (translate G n a) _ f⟩
  · intro x; obtain ⟨v, rfl⟩ := (vertexEquiv k (difference G n)).surjective x
    refine vertex_map k _ (translate G n a) _ v v ?_
    have e := diff_zero G n v.1 v.2
    funext i
    have h1 := congrFun e (i + a)
    have h2 := congrFun e i
    change v.1 (i + a) = v.1 i
    rw [← h1, ← h2]; rfl
  · intro x; obtain ⟨f, rfl⟩ := edge_surj k (difference G n) x
    rw [rotation, edge_map k]
    have key : ∀ m : ℤ, ∃ w : values G n, ∀ i, w (i + 1) - w i = f (i + (m : ZMod n)) - f i := by
      intro m
      induction m using Int.induction_on with
      | zero => exact ⟨0, fun i => by simp⟩
      | succ m ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨fun i => f (i + ((m : ℤ) : ZMod n)) + w i, fun i => ?_⟩
        have e : i + (((m : ℤ) + 1 : ℤ) : ZMod n) = i + 1 + ((m : ℤ) : ZMod n) := by push_cast; ring
        rw [e]
        calc f (i + 1 + ((m : ℤ) : ZMod n)) + w (i + 1) - (f (i + ((m : ℤ) : ZMod n)) + w i)
            = f (i + 1 + ((m : ℤ) : ZMod n)) - f (i + ((m : ℤ) : ZMod n)) + (w (i + 1) - w i) := by
              abel
          _ = _ := by rw [hw]; abel
      | pred m ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨fun i => w i - f (i + ((-(m : ℤ) - 1 : ℤ) : ZMod n)), fun i => ?_⟩
        have e : i + 1 + ((-(m : ℤ) - 1 : ℤ) : ZMod n) = i + ((-(m : ℤ) : ℤ) : ZMod n) := by
          push_cast; ring
        simp only [e]
        calc w (i + 1) - f (i + ((-(m : ℤ) : ℤ) : ZMod n)) -
              (w i - f (i + ((-(m : ℤ) - 1 : ℤ) : ZMod n)))
            = (w (i + 1) - w i) - f (i + ((-(m : ℤ) : ℤ) : ZMod n)) +
                f (i + ((-(m : ℤ) - 1 : ℤ) : ZMod n)) := by abel
          _ = _ := by rw [hw]; abel
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨w, hw⟩ := key m
    rw [← sub_eq_zero, ← map_sub, edgeClass_zero]
    exact ⟨w, funext fun i => by rw [difference_apply]; exact hw i⟩

/-- **Transfer on polygon and sphere coordinates.** For a cyclic $n$-sheet circle cover
with an attached sphere of dimension at least two, cellular transfer multiplies by $n$
on degree-zero constants, is the identity on degree-one circulation, and sums the $n$
attached sphere values in the sphere degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, printed pp. 321–322, for transfer and Example 3G.2. The
three transfer formulas in cellular coordinates are derived here. -/
theorem transfer_classes :
    (∀ g, homologyMap (transfer G n k) 0 (coverZero G n k g) = baseZero G k (n • g)) ∧
    (∀ x, baseOne G k (homologyMap (transfer G n k) 1 x) = coverOne G n k x) ∧
    (∀ f, homologyMap (transfer G n k) (k + 2) (sphereClass k (difference G n) f) =
      sphereClass k 0 (totalValue G n f)) := by
  refine ⟨fun g => vertex_map k _ (totalValue G n) _ (coverVertices G n g)
    (baseVertices G (n • g)) (total_const G n g), ?_, fun f => sphere_map k _ (totalValue G n) _ f⟩
  intro x; obtain ⟨f, rfl⟩ := edge_surj k (difference G n) x
  rw [transfer, edge_map k, baseOne_class, coverOne_class]

abbrev fixedClasses (i : ℕ) : Set ((cover G n k).homology i) :=
  {x | ∀ a, homologyMap (rotation G n k a) i x = x}

/-- **Pullback image versus the deck-invariant classes.** In the cellular cohomology of the
cyclic $n$-sheet cover of the circle wedged with an $s$-sphere, $s\ge2$, the pullback image
is the full deck-invariant subgroup in degrees zero and $s$. In degree one every class is
invariant, but a class is in the image precisely when its circulation belongs to $nG$,
where $G$ is the abelian coefficient group. In the sphere degree the fixed classes are
exactly those with constant sphere value.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322. -/
theorem image_and_invariants :
    Set.range (homologyMap (pull G n k) 0) = fixedClasses G n k 0 ∧
    fixedClasses G n k 1 = Set.univ ∧
    (∀ x, x ∈ Set.range (homologyMap (pull G n k) 1) ↔ ∃ g : G, n • g = coverOne G n k x) ∧
    Set.range (homologyMap (pull G n k) (k + 2)) = fixedClasses G n k (k + 2) := by
  refine ⟨?_, Set.eq_univ_of_forall (fun x a => (rotation_classes G n k a).2.1 x), ?_, ?_⟩
  · ext x; constructor
    · exact fun _ a => (rotation_classes G n k a).1 x
    · intro _; obtain ⟨g, rfl⟩ := (coverZero G n k).surjective x
      exact ⟨_, (pull_classes G n k).1 g⟩
  · intro x; constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, ((pull_classes G n k).2.1 w).symm⟩
    · rintro ⟨g, hg⟩; refine ⟨(baseOne G k).symm g, (coverOne G n k).injective ?_⟩
      rw [(pull_classes G n k).2.1, LinearEquiv.apply_symm_apply, hg]
  · ext x; obtain ⟨f, rfl⟩ := (sphereClass k (difference G n)).surjective x
    constructor
    · rintro ⟨w, hw⟩ a; obtain ⟨g, rfl⟩ := (sphereClass k (0 : G →ₗ[ℤ] G)).surjective w
      rw [(pull_classes G n k).2.2] at hw
      have e := (sphereClass k (difference G n)).injective hw
      rw [← e, (rotation_classes G n k a).2.2]; rfl
    · intro hf; use sphereClass k (0 : G →ₗ[ℤ] G) (f 0)
      rw [(pull_classes G n k).2.2]; congr 1; funext i
      have e := (sphereClass k (difference G n)).injective <|
        ((rotation_classes G n k i).2.2 f).symm.trans (hf i)
      change f 0 = f i
      have e₀ : f (0 + i) = f 0 := congrFun e 0
      simpa only [zero_add] using e₀.symm

omit [NeZero n] in
private lemma zero_sheets_exact (f : values G 0) : ∃ w, difference G 0 w = f := by
  let w : values G 0 := fun (i : ℤ) => match i with
    | Int.ofNat m => ∑ j ∈ Finset.range m, f (j : ℤ)
    | Int.negSucc m => -∑ j ∈ Finset.range (m + 1), f (Int.negSucc j)
  refine ⟨w, funext fun i => ?_⟩
  rw [difference_apply]
  rcases i with m | m
  · change w (Int.ofNat (m + 1)) - w (Int.ofNat m) = f (Int.ofNat m)
    simp only [w, Finset.sum_range_succ]; abel
  · rcases m with _ | m
    · change (∑ j ∈ Finset.range 0, f (j : ℤ)) - -(∑ j ∈ Finset.range (0 + 1), f (Int.negSucc j)) =
        f (Int.negSucc 0)
      simp only [Finset.sum_range_zero, zero_add, Finset.sum_range_one, zero_sub, neg_neg]
    · change w (Int.negSucc m) - w (Int.negSucc (m + 1)) = f (Int.negSucc (m + 1))
      simp only [w, Finset.sum_range_succ (n := m + 1)]; abel

omit [NeZero n] in
private lemma zero_sheets_one (y : (cover G 0 k).homology 1) : y = 0 := by
  obtain ⟨f, rfl⟩ := edge_surj k (difference G 0) y
  exact (edgeClass_zero k _ f).mpr (zero_sheets_exact G f)

omit [NeZero n] in
lemma pull_one_kernel (x : (downstairs G k).homology 1) :
    homologyMap (pull G n k) 1 x = 0 ↔ n • baseOne G k x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_smul, iff_true]; exact zero_sheets_one G k _
  · have : NeZero n := ⟨hn.ne'⟩
    rw [← (coverOne G n k).map_eq_zero_iff, (pull_classes G n k).2.1]

omit [NeZero n] in
lemma pull_one_bijective_iff : Function.Bijective (homologyMap (pull G n k) 1) ↔
    Function.Bijective (fun g : G => n • g) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_smul]
    constructor
    · intro hb
      have hs : Subsingleton G := ⟨fun a b => (baseOne G k).symm.injective <|
        hb.1 ((zero_sheets_one G k _).trans (zero_sheets_one G k _).symm)⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨g, Subsingleton.elim _ _⟩⟩
    · intro hb
      have hs : Subsingleton G := ⟨fun a b => hb.1 rfl⟩
      have hA : Subsingleton ((downstairs G k).homology 1) := (baseOne G k).toEquiv.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, (zero_sheets_one G k _).trans
        (zero_sheets_one G k y).symm⟩⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let f := homologyMap (pull G n k) 1
    have h : (fun g : G => n • g) = coverOne G n k ∘ f ∘ (baseOne G k).symm := by
      funext g; exact (((pull_classes G n k).2.1 ((baseOne G k).symm g)).trans
        (congrArg (n • ·) ((baseOne G k).apply_symm_apply g))).symm
    rw [h, Function.Bijective.of_comp_iff' (coverOne G n k).bijective,
      Function.Bijective.of_comp_iff _ (baseOne G k).symm.bijective]

end Coordinates

/-- **Division-ring and integral coefficients in degree one of the cyclic wedge cover.** Let
the cyclic cover have $n$ sheets. If $n$ is nonzero in the coefficient division ring,
degree-one pullback is bijective. When a natural number $p$ divides $n$, degree-one pullback
over $\mathbb Z/p$ is zero; the case of a prime $p$, over the field $\mathbb F_p$, is a special
case. With integral coefficients and $n>1$ its image omits the class of circulation one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for rational, prime-field and
integer coefficients; its rational and prime-field cases are special cases of the first two
parts. The calculation for arbitrary coefficient division rings and arbitrary divisors $p$ is
derived here. -/
theorem coefficient_contrast (k : ℕ) :
    (∀ (F : Type u) [DivisionRing F], (n : F) ≠ 0 →
      Function.Bijective (homologyMap (pull F n k) 1)) ∧
    (∀ (p : ℕ), p ∣ n → homologyMap (pull (ZMod p) n k) 1 = 0) ∧
    (1 < n → (coverOne ℤ n k).symm 1 ∉ Set.range (homologyMap (pull ℤ n k) 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F inst hn
    rw [pull_one_bijective_iff]
    simp only [nsmul_eq_mul]
    exact ⟨mul_right_injective₀ hn, fun y => ⟨(n : F)⁻¹ * y, by
      change (n : F) * ((n : F)⁻¹ * y) = y; rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]⟩⟩
  · intro p hd
    apply ModuleCat.hom_ext; ext x
    apply (coverOne (ZMod p) n k).injective
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul] using
      (pull_classes (ZMod p) n k).2.1 x
  · intro hn h
    obtain ⟨g, hg⟩ := (image_and_invariants ℤ n k).2.2.1 _ |>.mp h
    rw [LinearEquiv.apply_symm_apply, nsmul_eq_mul] at hg
    have hd : (n : ℤ) ∣ (1 : ℤ) := ⟨g, hg.symm⟩
    have hnat : n ∣ 1 := Int.natCast_dvd_natCast.mp hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) hnat

end CyclicWedgeCover.Cellular
