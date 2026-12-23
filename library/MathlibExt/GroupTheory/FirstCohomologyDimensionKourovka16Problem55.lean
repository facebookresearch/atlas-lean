/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# First cohomology of a faithful absolutely irreducible representation

A faithful absolutely irreducible representation of dimension 19 over the field of three
elements has at least three linearly independent first cohomology classes. This refutes
the bound in Kourovka Problem 16.55.


## Attribution
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.55 (V. D.
Mazurov). UnsolvedMath record UM-00701247 (`KOU-16.55`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FirstCohomologyDimensionKourovka16Problem55Wanted

/-- **Absolutely irreducible representations.** A representation $\rho$ of a group $G$ on a vector
space $V$ over a field $k$ is absolutely irreducible when $V \neq 0$, the only $G$-invariant
subspaces of $V$ are $0$ and $V$, and every $k$-linear endomorphism of $V$ commuting with
$\rho(g)$ for all $g \in G$ is a scalar multiple of the identity.

For a finite-dimensional irreducible module this is equivalent to irreducibility over an algebraic
closure of $k$. -/
def IsAbsolutelyIrreducible {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ (∀ W : Submodule k V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ φ : V →ₗ[k] V, (∀ g : G, φ ∘ₗ ρ g = ρ g ∘ₗ φ) → ∃ c : k, φ = c • LinearMap.id

/-- **Mazurov's question on first cohomology (Kourovka 16.55).** The proposition that for every
field $k$, every finite group $G$ and every faithful absolutely irreducible representation $\rho$
of $G$ on a finite-dimensional $k$-vector space $V$, the first cohomology group $H^1(G, V)$ has
dimension at most $2$ over $k$. -/
def firstCohomologyDimAtMostTwo : Prop :=
  ∀ (k : Type) [Field k] (G : Type) [Group G] [Finite G] (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V), Function.Injective ρ →
    IsAbsolutelyIrreducible ρ → Module.finrank k (groupCohomology.H1 (Rep.of ρ)) ≤ 2

private abbrev K := ZMod 3
private abbrev V := Fin 19 → K
private abbrev T := Fin 3 → K
private abbrev E := V × T
private abbrev X := Fin 112
private abbrev PointForms := X → E →ₗ[K] K

-- The group fixes the quotient coordinates and permutes the evaluations on the extension.
private def Preserves (L : PointForms) (g : E ≃ₗ[K] E) : Prop :=
  (∀ z, (g z).2 = z.2) ∧ ∀ x, ∃ y, ∀ z, L x (g z) = L y z

private theorem preserves_mul {L : PointForms} {g h : E ≃ₗ[K] E}
    (hg : Preserves L g) (hh : Preserves L h) : Preserves L (g * h) := by
  refine ⟨fun z => (hg.1 (h z)).trans (hh.1 z), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hg.2 x
  obtain ⟨w, hw⟩ := hh.2 y
  exact ⟨w, fun z => (hy (h z)).trans (hw z)⟩

private def symmetryGroup (L : PointForms) : Subgroup (E ≃ₗ[K] E) where
  carrier := {g | Preserves L g ∧ Preserves L g⁻¹}
  one_mem' := by
    have h : Preserves L 1 := ⟨fun _ => rfl, fun x => ⟨x, fun _ => rfl⟩⟩
    exact ⟨h, by simpa using h⟩
  mul_mem' := fun {g h} hg hh => ⟨preserves_mul hg.1 hh.1, by
    simpa only [mul_inv_rev] using preserves_mul hh.2 hg.2⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩

private instance instFiniteSymmetryGroup (L : PointForms) : Finite (symmetryGroup L) :=
  Finite.of_injective (fun g : symmetryGroup L => (g.val : E → E))
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))

private def action (L : PointForms) : Representation K (symmetryGroup L) V where
  toFun g := (LinearMap.fst K V T).comp
    (g.val.toLinearMap.comp (LinearMap.inl K V T))
  map_one' := by ext; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change ((g.val) (h.val (v, 0))).1 = (g.val ((h.val (v, 0)).1, 0)).1
    congr 2
    exact Prod.ext rfl (h.property.1.1 _)

private theorem action_faithful (L : PointForms)
    (hX : Function.Injective fun x v => L x (v, 0))
    (hE : Function.Injective fun z x => L x z) : Function.Injective (action L) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  apply hE
  funext x
  obtain ⟨a, ha⟩ := g.property.1.2 x
  obtain ⟨b, hb⟩ := h.property.1.2 x
  have eqv (v : V) : g.val (v, 0) = h.val (v, 0) :=
    Prod.ext (LinearMap.congr_fun e v) ((g.property.1.1 _).trans (h.property.1.1 _).symm)
  have hab : a = b := hX (funext fun v =>
    (ha (v, 0)).symm.trans ((congrArg (L x) (eqv v)).trans (hb (v, 0))))
  exact (ha z).trans (hab ▸ (hb z).symm)

private def shift (L : PointForms) (g : symmetryGroup L) : T →ₗ[K] V :=
  (LinearMap.fst K V T).comp (g.val.toLinearMap.comp (LinearMap.inr K V T))

private theorem apply_pair (L : PointForms) (g : symmetryGroup L) (v : V) (t : T) :
    g.val (v, t) = (action L g v + shift L g t, t) := by
  apply Prod.ext
  · have he : (v, t) = (v, (0 : T)) + ((0 : V), t) := by simp
    change (g.val (v, t)).1 = (g.val (v, 0)).1 + (g.val (0, t)).1
    rw [he, map_add]
    rfl
  · exact g.property.1.1 _

open groupCohomology in
private noncomputable def shifts (L : PointForms) :
    T →ₗ[K] cocycles₁ (Rep.of (action L)) where
  toFun t := ⟨fun g => shift L g t, (mem_cocycles₁_iff _).2 fun g h => by
    change (g.val (h.val (0, t))).1 = action L g (shift L h t) + shift L g t
    rw [apply_pair L h, map_zero, zero_add, apply_pair]⟩
  map_add' _ _ := Subtype.ext (funext fun g => (shift L g).map_add _ _)
  map_smul' _ _ := Subtype.ext (funext fun g => (shift L g).map_smul _ _)

-- A shift represents zero in first cohomology exactly when its quotient vector has a fixed lift.
open groupCohomology in
private theorem three_le (L : PointForms)
    (hfixed : ∀ z : E, (∀ g : symmetryGroup L, g.val z = z) → z.2 = 0) :
    3 ≤ Module.finrank K (H1 (Rep.of (action L))) := by
  let A := Rep.of (action L)
  let π := (H1π A).hom
  have instLocalAuto1 : Finite A := inferInstanceAs (Finite V)
  have instLocalAuto2 : Finite (cocycles₁ A) :=
    Finite.of_injective (fun f : cocycles₁ A => (f : symmetryGroup L → A)) Subtype.val_injective
  have : FiniteDimensional K (cocycles₁ A) := Module.Finite.of_finite
  have : FiniteDimensional K (H1 A) :=
    Module.Finite.of_surjective π ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have hi : Function.Injective (π.comp (shifts L)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    obtain ⟨v, hv⟩ := (H1π_eq_zero_iff (shifts L t)).mp ht
    apply hfixed (-v, t)
    intro g
    have he := congrFun hv g
    change action L g v - v = shift L g t at he
    rw [apply_pair, map_neg, ← he]
    simp [sub_eq_add_neg]
  simpa [T] using LinearMap.finrank_le_finrank_of_injective hi

private abbrev I := Fin 19
private abbrev J := Fin 19 ⊕ Fin 3

private instance instDecidableForallJ (p : J → Prop) [DecidablePred p] :
    Decidable (∀ j, p j) :=
  decidable_of_iff ((∀ i, p (.inl i)) ∧ (∀ i, p (.inr i))) Sum.forall.symm

private def pos : J → Fin 22 := finSumFinEquiv

private def digit (r i : Nat) : K := ((r / 3 ^ i % 3 : Nat) : K)

private def coordinates : E ≃ₗ[K] (J → K) where
  toFun z := Sum.elim z.1 z.2
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := funext fun i => by cases i <;> rfl
  map_add' _ _ := funext fun i => by cases i <;> rfl
  map_smul' _ _ := funext fun i => by cases i <;> rfl

-- Rows are written least significant ternary digit first. The first nineteen
-- digits give the quadratic functions on the isotropic lines in six variables.
-- The final three functions are fixed modulo that nineteen-dimensional space.
private def pointRows : Vector Nat 112 := #v[
  7805349029, 234874625, 661511553, 610511807, 10052986589, 25452536064, 16738377993,
  28161749525, 20992286528, 25641163058, 20742263648, 4384463034, 26282751346, 26574704967,
  25839120537, 4406521220, 20972631669, 23458777142, 634870464, 4165309106, 19038489523,
  15387808241, 7850780161, 19996290648, 20850361499, 30122952439, 14348288263, 29035435539,
  716838220, 24306643977, 1625639805, 10303528922, 19299366656, 14554788145, 22847978013,
  23215803248, 28725976106, 22290749313, 1730164966, 18026762066, 17017236640, 14327005962,
  10424210706, 17177234822, 23179572721, 20776395803, 28608567106, 1019888446, 20258140026,
  3048773213, 4412035063, 14285338737, 5276772613, 16661496123, 19953767927, 4412822326,
  26159080595, 10644644707, 4109603761, 16976860538, 27185957607, 22825922123, 4628525702,
  1078737450, 7885257481, 20211950704, 3679849831, 848849108, 16450652716, 1585829158,
  10885747744, 12773489217, 19928550613, 15280922039, 9720714786, 746849200, 8103881876,
  28345437623, 23349664076, 2821295587, 20779122513, 14986631278, 7503775469, 14547167293,
  25697029829, 4518039757, 11230128509, 8733104293, 7946905396, 21637954645, 764564442,
  8100688459, 7504700207, 18304438290, 7218783988, 7331831384, 7145161663, 7822028173,
  8045531533, 7918170428, 7095902659, 8114774606, 8090970106, 7014127175, 7057451904,
  8000875888, 7962028207, 8034521504, 7193892711, 7299845048, 8090066564, 7604296306]

private def generatorRows : Vector (Vector Nat 22) 2 := #v[
  #v[
    23243398822, 7684636860, 6236991579, 4988105226, 2047228839, 6689011671, 14618583810,
    4238005779, 5104786131, 30974743440, 1289394207, 29752074846, 27506560203, 14309462268,
    9018142614, 22939709814, 26577607167, 38913291, 30151915308, 1162261467, 3486784401,
    10460353203],
  #v[
    2153950056, 21828525733, 16354033893, 24093566643, 3209155686, 24084866763, 22125069810,
    14781007926, 21078406602, 15032399256, 23340888720, 9896533911, 22563784197,
    27466091955, 28295828091, 17605737099, 1694785032, 6262861599, 13218512310, 1162261467,
    3486784401, 10460353203]]

private def pointMaps : Vector (Vector X 112) 2 := #v[
  #v[
    21, 0, 16, 1, 78, 2, 63, 3, 86, 4, 15, 5, 64, 6, 41, 7, 71, 8, 104, 9, 88, 10, 47, 11,
    54, 12, 111, 13, 105, 14, 51, 99, 17, 46, 18, 110, 19, 74, 20, 77, 22, 80, 23, 24, 25,
    43, 26, 81, 27, 62, 28, 29, 89, 30, 31, 100, 32, 50, 33, 84, 34, 35, 36, 37, 97, 38, 65,
    39, 69, 40, 85, 42, 44, 45, 48, 66, 61, 109, 49, 52, 53, 94, 101, 55, 56, 57, 59, 58,
    91, 83, 60, 75, 67, 90, 68, 107, 70, 98, 72, 73, 102, 76, 79, 82, 108, 96, 87, 92, 93,
    95, 103, 106],
  #v[
    16, 20, 0, 51, 1, 49, 2, 81, 3, 97, 4, 44, 5, 65, 6, 62, 7, 88, 8, 35, 9, 23, 10, 34,
    11, 89, 12, 52, 13, 76, 14, 15, 36, 17, 107, 18, 24, 19, 77, 21, 42, 22, 60, 84, 80, 25,
    96, 26, 28, 27, 71, 56, 29, 30, 63, 31, 64, 32, 74, 33, 40, 104, 75, 99, 37, 85, 38, 72,
    39, 101, 41, 43, 50, 79, 45, 46, 47, 48, 100, 94, 105, 53, 54, 55, 111, 91, 57, 83, 58,
    59, 61, 66, 69, 67, 103, 68, 87, 70, 90, 108, 73, 78, 106, 92, 82, 86, 95, 102, 98, 93,
    110, 109]]

private def pivotPoints : Vector X 22 := #v[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26]

private def reconstructionRows : Vector Nat 22 := #v[
  24841184561, 19404282630, 3850063930, 18939480973, 3903804374, 19866908613, 6092132174,
  16199505884, 29657542509, 3052240342, 3686100064, 30088944828, 25946518822, 20952451030,
  20746481168, 11774111066, 17768058379, 5888148987, 31121530988, 9696110490, 12274303761,
  6732942321]

private def powerRows : Vector (Vector Nat 19) 7 := #v[
  #v[
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969,
    14348907, 43046721, 129140163, 387420489],
  #v[
    1160430949, 711068058, 425684244, 339059358, 884967372, 877704336, 671446206, 751221378,
    455740263, 755945298, 127132740, 695538171, 774546462, 362324664, 882312345, 856741941,
    1007854893, 38913291, 1095378633],
  #v[
    198286300, 987918201, 1030547205, 496080855, 32888595, 70912503, 295269300, 855832635,
    52527132, 448750773, 699159600, 884582694, 199683576, 956311920, 822195117, 232645284,
    25680078, 259112601, 1011262482],
  #v[
    921058183, 1086671295, 936279729, 169151706, 274697082, 415598715, 15119217, 941349843,
    675649245, 299582712, 791347698, 1060104105, 403256772, 37368945, 40555188, 142263729,
    776735577, 133274835, 808081515],
  #v[
    155340064, 420361929, 568976670, 558195228, 1037786706, 26774838, 10216449, 276215094,
    271174293, 687631563, 1075853952, 395083233, 3741570, 540538101, 274111200, 282199770,
    389527077, 1060343892, 1037355021],
  #v[
    529438993, 6516408, 135902142, 402502062, 837060648, 260234844, 926307279, 686031324,
    668262459, 1050683469, 534556788, 266334393, 411395181, 154909869, 816708462, 646177602,
    652393527, 425846592, 164669268],
  #v[
    161228344, 143491782, 258459801, 275838297, 274271724, 161262876, 145656414, 280625394,
    71943798, 548486481, 129514440, 17894337, 14550384, 145442307, 129538497, 14369082,
    14548410, 17562096, 356757]]

private def dualRows : Vector Nat 19 := #v[
  931541959, 21465387, 873692076, 988955943, 682781442, 212302330, 1156053102, 739680377,
  390572121, 529826972, 224279335, 721393943, 853195197, 127702814, 727933856, 785897635,
  436629951, 581889853, 494560154]

private def dualInverseRows : Vector Nat 19 := #v[
  8679642, 718978289, 159514548, 808930458, 670020342, 360058247, 1022367393, 579193844,
  1134992610, 1043703326, 1032915025, 272461655, 870051749, 965476242, 445309666, 648283517,
  710307331, 803605235, 1112471744]

private def points : Matrix X J K := fun x j => digit pointRows[x] (pos j)
private def step (s : Fin 2) : Matrix J J K :=
  fun i j => digit generatorRows[s][pos i] (pos j)
private def permute (s : Fin 2) (x : X) : X := pointMaps[s][x]
private def piv (j : J) : X := pivotPoints[pos j]
private def restore : Matrix J J K := fun i j => digit reconstructionRows[pos i] (pos j)
private def differences : Matrix J J K := fun i j => points (piv i) j - points 0 j
private def minor (s : Fin 2) : Matrix I I K := fun i j => step s (.inl i) (.inl j)
private def powers (j : Fin 7) : Matrix I I K := fun i k => digit powerRows[j][i] k
private def dual : Matrix I I K := fun i j => digit dualRows[i] j
private def dualInv : Matrix I I K := fun i j => digit dualInverseRows[i] j

private def form (x : X) : E →ₗ[K] K :=
  (LinearMap.proj x).comp (points.mulVecLin.comp coordinates.toLinearMap)

private def move (s : Fin 2) : E →ₗ[K] E :=
  coordinates.symm.toLinearMap.comp ((step s).mulVecLin.comp coordinates.toLinearMap)

section

set_option maxRecDepth 16000

set_option maxHeartbeats 2000000 in
-- The certificate multiplies two 22 by 22 matrices over the field of three elements.
private theorem restore_mul : restore * differences = 1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- This checks both generator actions on all 112 point evaluations in 22 coordinates.
private theorem points_step (s : Fin 2) :
    points * step s = points.submatrix (permute s) id := by
  have h : ∀ s x j, (points * step s) x j = points (permute s x) j := by decide +kernel
  exact funext fun x => funext (h s x)

set_option maxHeartbeats 2000000 in
-- The finite search finds a preimage of each of the 112 points under each permutation.
private theorem permute_onto : ∀ s, Function.Surjective (permute s) := by
  change ∀ s x, ∃ y, permute s y = x
  decide +kernel

private theorem descent : ∀ x : X, x ≠ 0 → ∃ s, permute s x < x := by decide +kernel

set_option maxHeartbeats 2000000 in
-- The pairwise separation check ranges over all ordered pairs of points.
private theorem distinguish : ∀ x y : X, x ≠ y → ∃ i : I,
    points x (.inl i) ≠ points y (.inl i) := by decide +kernel

private theorem bottom_rows : ∀ s i j, step s (.inr i) j = (1 : Matrix J J K) (.inr i) j := by
  decide +kernel

private def parent (i : I) : I := ⟨i.val / 2, by omega⟩
private def branch (i : I) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem column_step : ∀ i : I, i ≠ 0 → ∀ k, minor (branch i) k (parent i) =
    (1 : Matrix I I K) k i := by decide +kernel

private theorem matrix_eq_of_check (A B : Matrix I I K) (h : decide (A = B) = true) : A = B :=
  of_decide_eq_true h

private theorem row_step : ∀ i : I, i ≠ 0 → ∀ j,
    (dual * minor (branch i)) (parent i) j = dual i j := by
  have h : @Eq (Matrix I I K)
      (fun i j => if i = 0 then dual i j else (dual * minor (branch i)) (parent i) j) dual := by
    apply matrix_eq_of_check
    decide +kernel
  intro i hi j
  simpa [hi] using congrFun (congrFun h i) j

set_option maxHeartbeats 2000000 in
-- Checking the inverse involves a dot product for each of the 361 entries.
private theorem dual_left_inverse : dualInv * dual = 1 := by
  decide +kernel

private theorem powers_zero : powers 0 = 1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- The kernel checks six full products of 19 by 19 matrices.
private theorem powers_succ (a : Fin 6) :
    powers a.succ = minor 0 * powers a.castSucc := by
  have h : ∀ a : Fin 6, powers a.succ = minor 0 * powers a.castSucc := by decide +kernel
  exact h a

private theorem sum_powers : (∑ a, powers a) = fun i j => if i = 0 then dual 0 j else 0 := by
  apply matrix_eq_of_check
  decide +kernel

end

open Matrix

private theorem constant_iff_zero (z : E) (h : ∀ x, form x z = form 0 z) : z = 0 := by
  have hd : differences *ᵥ coordinates z = 0 := by
    funext i
    change (fun j => points (piv i) j - points 0 j) ⬝ᵥ coordinates z = 0
    rw [show (fun j => points (piv i) j - points 0 j) = points (piv i) - points 0 from rfl,
      sub_dotProduct, sub_eq_zero]
    exact h (piv i)
  apply coordinates.injective
  simpa only [mulVec_mulVec, restore_mul, one_mulVec, mulVec_zero, map_zero] using
    congrArg (restore.mulVec) hd

private theorem points_injective : Function.Injective fun z x => form x z := by
  intro z w h
  apply sub_eq_zero.mp
  apply constant_iff_zero
  intro x
  simp only [map_sub, congrFun h x, congrFun h 0, sub_self]

private theorem points_distinct : Function.Injective fun x v => form x (v, 0) := by
  intro x y h
  by_contra hxy
  obtain ⟨i, hi⟩ := distinguish x y hxy
  apply hi
  have he : coordinates (Pi.single i 1, 0) = Pi.single (.inl i) 1 := by
    funext j
    change Sum.elim (Pi.single i (1 : K)) (0 : T) j = (Pi.single (.inl i) 1 : J → K) j
    cases j <;> simp [Pi.single_apply]
  have hv := congrFun h (Pi.single i 1)
  change (points *ᵥ coordinates (Pi.single i 1, 0)) x =
    (points *ᵥ coordinates (Pi.single i 1, 0)) y at hv
  simpa only [he, mulVec_single_one, col_apply] using hv

private theorem form_move (s : Fin 2) (x : X) (z : E) :
    form x (move s z) = form (permute s x) z := by
  change (points *ᵥ coordinates (coordinates.symm (step s *ᵥ coordinates z))) x = _
  rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, points_step]
  rfl

private noncomputable def generator (s : Fin 2) : symmetryGroup form := by
  have hi : Function.Injective (move s) := by
    intro z w he
    apply points_injective
    funext y
    obtain ⟨x, rfl⟩ := permute_onto s y
    exact (form_move s x z).symm.trans ((congrArg (form x) he).trans (form_move s x w))
  let g := LinearEquiv.ofBijective (move s) ⟨hi, Finite.surjective_of_injective hi⟩
  have hq (z : E) : (g z).2 = z.2 := by
    funext i
    change (step s (.inr i)) ⬝ᵥ coordinates z = z.2 i
    rw [funext (bottom_rows s i)]
    exact congrFun (one_mulVec (coordinates z)) (.inr i)
  exact ⟨g, ⟨⟨hq, fun x => ⟨_, form_move s x⟩⟩, ⟨fun z => by
    simpa using (hq (g.symm z)).symm, fun x => by
      obtain ⟨y, hy⟩ := permute_onto s x
      refine ⟨y, fun z => ?_⟩
      have he : form y (g (g.symm z)) = form (permute s y) (g.symm z) := form_move _ _ _
      change form x (g.symm z) = form y z
      simpa only [hy, LinearEquiv.apply_symm_apply] using he.symm⟩⟩⟩

private theorem fixed_zero (z : E) (h : ∀ g : symmetryGroup form, g.val z = z) : z = 0 := by
  apply constant_iff_zero
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases h0 : x = 0
    · rw [h0]
    obtain ⟨s, hs⟩ := descent x h0
    have hm : move s z = z := h (generator s)
    exact ((congrArg (form x) hm).symm.trans (form_move _ _ _)).trans (ih _ hs)

private theorem act_generator (s : Fin 2) (v : V) :
    action form (generator s) v = minor s *ᵥ v := by
  funext i
  change (∑ j : J, step s (.inl i) j * Sum.elim v (0 : T) j) = _
  simp [Fintype.sum_sum_type, minor, mulVec, dotProduct]

private theorem project_sum (v : V) :
    (∑ a, powers a *ᵥ v) = Pi.single 0 ((dual *ᵥ v) 0) := by
  rw [← sum_mulVec, sum_powers]
  funext i
  by_cases hi : i = 0
  · subst i
    simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, hi]

private theorem translate_row (j : I) (hj : j ≠ 0) (v : V) :
    (dual *ᵥ (minor (branch j) *ᵥ v)) (parent j) = (dual *ᵥ v) j := by
  rw [mulVec_mulVec]
  change ((dual * minor (branch j)) (parent j)) ⬝ᵥ v = dual j ⬝ᵥ v
  rw [funext (row_step j hj)]

private theorem translate_column (i : I) (hi : i ≠ 0) (c : K) :
    minor (branch i) *ᵥ Pi.single (parent i) c = Pi.single i c := by
  rw [mulVec_single]
  funext k
  change minor (branch i) k (parent i) * c = (Pi.single i c : V) k
  rw [column_step i hi]
  by_cases hk : k = i <;> simp [Matrix.one_apply, hk]

private theorem parent_lt (i : I) (hi : i ≠ 0) : parent i < i := by
  have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  exact Nat.div_lt_self hpos (by decide : 1 < 2)

-- The norm of the first generator has rank one. Acting on its left and right
-- moves its image vector and its defining linear form through respective bases.
private theorem extract_coordinates (P : V → V → Prop) (hz : P 0 0)
    (ha : ∀ {v w x y}, P v w → P x y → P (v + x) (w + y))
    (hg : ∀ s v w, P v w → P (minor s *ᵥ v) (minor s *ᵥ w))
    (v w : V) (h : P v w) (i j : I) :
    P (Pi.single i ((dual *ᵥ v) j)) (Pi.single i ((dual *ᵥ w) j)) := by
  have project (v w : V) (h : P v w) :
      P (Pi.single 0 ((dual *ᵥ v) 0)) (Pi.single 0 ((dual *ᵥ w) 0)) := by
    have hp (a : Fin 7) : P (powers a *ᵥ v) (powers a *ᵥ w) := by
      induction a using Fin.induction with
      | zero => simpa only [powers_zero, one_mulVec] using h
      | succ a ih =>
        simpa only [powers_succ, ← mulVec_mulVec] using hg 0 _ _ ih
    have hs (t : Finset (Fin 7)) :
        P (∑ a ∈ t, powers a *ᵥ v) (∑ a ∈ t, powers a *ᵥ w) := by
      induction t using Finset.induction_on with
      | empty => simpa using hz
      | insert a t hat ih => simpa [Finset.sum_insert, hat] using ha (hp a) ih
    simpa only [project_sum] using hs Finset.univ
  have rows (j : I) (v w : V) (h : P v w) :
      P (Pi.single 0 ((dual *ᵥ v) j)) (Pi.single 0 ((dual *ᵥ w) j)) := by
    induction j using WellFoundedLT.induction generalizing v w with
    | ind j ih =>
      by_cases hj : j = 0
      · subst j
        exact project v w h
      simpa only [translate_row j hj] using
        ih (parent j) (parent_lt j hj) _ _ (hg (branch j) v w h)
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      exact rows j v w h
    simpa only [translate_column i hi] using
      hg (branch i) _ _ (ih (parent i) (parent_lt i hi))

private theorem absolutely_irreducible : IsAbsolutelyIrreducible (action form) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hj : ∃ j, (dual *ᵥ v) j ≠ 0 := by
      by_contra! hc
      have he : dual *ᵥ v = 0 := funext hc
      exact hv' (by simpa only [mulVec_mulVec, dual_left_inverse, one_mulVec, mulVec_zero]
        using congrArg (dualInv.mulVec) he)
    obtain ⟨j, hj⟩ := hj
    have hg (s : Fin 2) (x y : V) (hx : x ∈ W) : minor s *ᵥ x ∈ W := by
      rw [← act_generator]
      exact hW _ _ hx
    apply top_unique
    intro x _
    rw [← Finset.univ_sum_single x]
    apply W.sum_mem
    intro i _
    have hsingle := extract_coordinates (fun a _ => a ∈ W) W.zero_mem
      (fun hp hq => W.add_mem hp hq) hg v v hv i j
    have hm := W.smul_mem (x i / (dual *ᵥ v) j) hsingle
    simpa only [← Pi.single_smul', smul_eq_mul, div_mul_cancel₀ _ hj] using hm
  · intro φ hφ
    let e : V := Pi.single 0 1
    have hg (s : Fin 2) (v w : V) (hw : φ v = w) :
        φ (minor s *ᵥ v) = minor s *ᵥ w := by
      subst w
      simpa only [LinearMap.comp_apply, act_generator] using
        LinearMap.congr_fun (hφ (generator s)) v
    let c := (dual *ᵥ (φ e)) 0
    refine ⟨c, (Pi.basisFun K I).ext fun i => ?_⟩
    have h := extract_coordinates (fun a b => φ a = b) (map_zero φ)
      (fun {v w x y} hv hx => by rw [map_add, hv, hx]) hg e (φ e) rfl i 0
    have he : (dual *ᵥ e) 0 = 1 := by
      rw [show e = Pi.single 0 1 from rfl, mulVec_single_one]
      change dual 0 0 = 1
      decide
    rw [he] at h
    simpa only [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← Pi.single_smul', smul_eq_mul, mul_one, c] using h

/--
**Negation of Kourovka Problem 16.55, as a statement to prove.**
The statement that it is not the case that for every field $k$, every finite group $G$ and every
faithful absolutely irreducible representation of $G$ on a finite-dimensional $k$-vector space $V$,
the first cohomology group $H^1(G, V)$ has dimension at most $2$ over $k$.

As of 7 December 2026, `firstCohomologyDimAtMostTwo_refuted` is proved in L. L. Scott, Some new
examples in 1-cohomology, J. Algebra 260 (2003), 416–425, Corollary 5 (p. 421); proved below.

Source: Kourovka Notebook, Problem 16.55 (V. D. Mazurov) (not read; unverified);
refutation: L. L. Scott, Some new examples in 1-cohomology, J. Algebra 260 (2003), 416-425,
Corollary 5 (p. 421); 19-dimensional characteristic-3 counterexample: J. N. Bray and R. A. Wilson,
J. Group Theory 11 (2008), 669-673, §3.
-/
public theorem firstCohomologyDimAtMostTwo_refuted : ¬ firstCohomologyDimAtMostTwo := by
  intro bound
  have upper := bound K (symmetryGroup form) V (action form)
    (action_faithful form points_distinct points_injective) absolutely_irreducible
  have lower := three_le form fun z hz => congrArg Prod.snd (fixed_zero z hz)
  omega

end MathlibExt.GroupTheory.FirstCohomologyDimensionKourovka16Problem55Wanted
