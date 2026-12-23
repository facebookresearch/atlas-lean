/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.CompactBoundaryTracks
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import MathlibExt.Topology.CWComplex.LocallyPathConnected
import MathlibExt.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-! # Assembling homotopies on the cells of a classical CW complex

The characteristic-disk and skeletal gluing arguments adapt the classical assembly of
ATLAS #33326 and are shared with `Topology/CWComplex/AsphericalExtension.lean`. Both the old
skeleton and each new disk are read back here, to keep the two prescribed ends of the homotopy.
-/
noncomputable section
open Set Metric Topology Function unitInterval ContinuousMap

namespace CWContraction
variable {Y : Type*} [TopologicalSpace Y]
local notation "Disk " n:arg => closedBall (0 : Fin n → ℝ) 1
local notation "Sphere " n:arg => sphere (0 : Fin n → ℝ) 1
open RelCWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C B : Set X} [RelCWComplex C B]

local notation "sk " C:arg n:arg => skeleton C (n : ℕ)

/-- **Characteristic map of a cell on its closed disk.** For an $n$-cell $i$ of a relative CW
complex $C$, the continuous map from the closed unit ball $D^n$ of $\mathbb{R}^n$ (with the sup
norm) to $C$ given by the characteristic map of $i$. -/
@[expose] public def characteristicDiskMap {n} (i : cell C n) : C(Disk n, C) :=
  ⟨fun t ↦ ⟨RelCWComplex.map n i t.val, closedCell_subset_complex n i ⟨t.val, t.2, rfl⟩⟩,
    (RelCWComplex.continuousOn n i).domRestrict.subtype_mk _⟩

/-- **Continuity on a CW complex is tested on the base and the cells.** A function $f$ from a
relative CW complex $C$ with base $B$ in a Hausdorff space is continuous if its restriction to $B$
is continuous and so is its composite with the characteristic map of every cell on its closed
disk. -/
public theorem continuous_of_comp_characteristicDiskMap (f : C → Y)
    (hB : Continuous (f ∘ Set.inclusion (base_subset_complex (C := C))))
    (h : ∀ n (i : cell C n), Continuous (f ∘ characteristicDiskMap i)) : Continuous f := by
  apply (isQuotientMap_characteristicSum C).continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨hB, continuous_sigma (fun ⟨n, i⟩ ↦ h n i)⟩

/-- **Point of the $n$-skeleton from the disk of an $n$-cell.** The image of a point $t$ of the
closed disk $D^n$ under the characteristic map of an $n$-cell, as a point of the $n$-skeleton. -/
public abbrev skeletonPointOfDisk {n} (i : cell C n) (t : Disk n) : sk C n :=
  ⟨RelCWComplex.map n i t.val, closedCell_subset_skeleton n i ⟨t.val, t.2, rfl⟩⟩

/-- **Point of the $n$-skeleton from the boundary of an $(n+1)$-cell.** The image of a point $t$
of the boundary sphere of $D^{n+1}$ under the characteristic map of an $(n+1)$-cell, as a point of
the $n$-skeleton. -/
public abbrev skeletonPointOfSphere (n) (i : cell C (n + 1)) (t : Sphere (n + 1)) : sk C n :=
  ⟨RelCWComplex.map (n + 1) i t.val, cellFrontier_subset_skeleton n i ⟨t.val, t.2, rfl⟩⟩

/-- **Inclusion of skeleta.** For $m \le n$, the inclusion of the $m$-skeleton of a relative CW
complex into its $n$-skeleton. -/
public abbrev skeletonInclusion {m n : ℕ} (h : m ≤ n) : sk C m → sk C n :=
  Set.inclusion (skeleton_mono (by exact_mod_cast h))

private def glue (n : ℕ) : (sk C n ⊕ (Σ _ : cell C (n + 1), Disk (n + 1))) → sk C (n + 1) :=
  Sum.elim (skeletonInclusion (Nat.le_succ n)) (fun v ↦ skeletonPointOfDisk v.1 v.2)

private lemma glue_surj (n : ℕ) : Surjective (glue (C := C) n) := by
  intro x
  have hx : x.val ∈ (sk C n : Set X) ∪ ⋃ j : cell C (n + 1), closedCell (n + 1) j := by
    rw [skeleton_union_iUnion_closedCell_eq_skeleton_succ]
    exact x.2
  rcases hx with h | h
  · exact ⟨.inl ⟨x.val, h⟩, rfl⟩
  · obtain ⟨j, t, ht, he⟩ := mem_iUnion.mp h
    exact ⟨.inr ⟨j, ⟨t, ht⟩⟩, Subtype.ext he⟩

/-- **Extending a map over the next skeleton.** Let $f$ be a continuous map from the $n$-skeleton
of a relative CW complex in a Hausdorff space to $Y$. For each $(n+1)$-cell $i$ with
characteristic map $\Phi_i$, let $g_i : D^{n+1} \to Y$ be continuous with $g_i(s) = f(\Phi_i(s))$
on the boundary sphere. Then some continuous map $F$ on the $(n+1)$-skeleton agrees with $f$ on
the $n$-skeleton and satisfies $F(\Phi_i(t)) = g_i(t)$ for every cell $i$ and every
$t \in D^{n+1}$. -/
public theorem exists_extension_skeleton_succ (n : ℕ) (f : C(sk C n, Y))
    (g : cell C (n + 1) → C(Disk (n + 1), Y))
    (hg : ∀ i (s : Sphere (n + 1)),
      g i ⟨s.val, sphere_subset_closedBall s.2⟩ = f (skeletonPointOfSphere n i s)) :
    ∃ F : C(sk C (n + 1), Y), (∀ x : sk C n, F (skeletonInclusion (Nat.le_succ n) x) = f x) ∧
      ∀ i t, F (skeletonPointOfDisk i t) = g i t := by
  let val := Sum.elim f (fun (v : Σ _ : cell C (n + 1), Disk (n + 1)) ↦ g v.1 v.2)
  let q := glue (C := C) n
  have boundary {i : cell C (n + 1)} {t : Disk (n + 1)}
      (hx : (skeletonPointOfDisk i t).val ∈ sk C n) : t.val ∈ Sphere (n + 1) := by
    by_contra hh
    have hball : t.val ∈ ball 0 1 := by
      rw [mem_ball_zero_iff]
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp t.2)
      exact fun hn ↦ hh (mem_sphere_zero_iff_norm.mpr hn)
    exact (disjoint_skeleton_openCell (j := i) (by exact_mod_cast Nat.lt_succ_self n)).le_bot
      ⟨hx, t.val, hball, rfl⟩
  -- A point is in the old skeleton or has a unique open-cell parameter. On the boundary
  -- the prescribed data agree even when an attaching map identifies points.
  have cases' (P : sk C (n + 1) → Y → Prop)
      (hs : ∀ x, P (skeletonInclusion (C := C) (Nat.le_succ n) x) (f x))
      (hi : ∀ i (t : Disk (n + 1)), (skeletonPointOfDisk i t).val ∉ sk C n →
        P (skeletonPointOfDisk i t) (g i t))
      (u : sk C n ⊕ (Σ _ : cell C (n + 1), Disk (n + 1))) : P (q u) (val u) := by
    rcases u with x | ⟨i, t⟩
    · exact hs x
    · by_cases h : (skeletonPointOfDisk i t).val ∈ sk C n
      · have ht := boundary h
        change P (skeletonPointOfDisk i t) (g i t)
        rw [hg i ⟨t.val, ht⟩]
        exact hs (skeletonPointOfSphere n i ⟨t.val, ht⟩)
      · exact hi i t h
  have interior {i : cell C (n + 1)} {t : Disk (n + 1)}
      (h : (skeletonPointOfDisk i t).val ∉ sk C n) : t.val ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp t.2)
    intro he
    exact h (skeletonPointOfSphere n i ⟨t.val, mem_sphere_zero_iff_norm.mpr he⟩).2
  have compat : ∀ u v, q u = q v → val u = val v := by
    apply fun u ↦ cases' (fun a z ↦ ∀ v, a = q v → z = val v) ?_ ?_ u
    · intro x v
      apply cases' (fun a z ↦ skeletonInclusion (C := C) (Nat.le_succ n) x = a → f x = z) ?_ ?_ v
      · intro y h
        exact congrArg f (Set.inclusion_injective _ h)
      · intro i t hi h
        exact (hi ((congrArg Subtype.val h) ▸ x.2)).elim
    · intro i t hi v
      apply cases' (fun a z ↦ skeletonPointOfDisk i t = a → g i t = z) ?_ ?_ v
      · intro y h
        exact (hi ((congrArg Subtype.val h).symm ▸ y.2)).elim
      · intro j s hj h
        have he := congrArg Subtype.val h
        have neq := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr
          (show ∃ x ∈ openCell (n + 1) i, x ∈ openCell (n + 1) j from
            ⟨_, ⟨t.val, interior hi, he⟩, ⟨s.val, interior hj, rfl⟩⟩))
        obtain rfl : i = j := sigma_mk_injective neq
        have ht : t.val = s.val := (RelCWComplex.map (n + 1) i).injOn
          (source_eq (n + 1) i ▸ interior (i := i) (t := t) hi)
          (source_eq (n + 1) i ▸ interior (i := i) (t := s) hj) he
        exact congrArg (g i) (Subtype.ext ht)
  let F (x : sk C (n + 1)) := val ((glue_surj n x).choose)
  have H u : F (q u) = val u := compat _ u (glue_surj n _).choose_spec
  have onSk (x : sk C n) : F (skeletonInclusion (Nat.le_succ n) x) = f x := H (.inl x)
  have onDisk (i : cell C (n + 1)) (t : Disk (n + 1)) : F (skeletonPointOfDisk i t) = g i t :=
    H (.inr ⟨i, t⟩)
  refine ⟨⟨F, continuous_of_comp_characteristicDiskMap (C := (sk C (n + 1) : Set X)) F ?_ ?_⟩,
    onSk, onDisk⟩
  · exact (f.continuous.comp (continuous_inclusion (sk C n).base_subset)).congr
      (fun _ ↦ (onSk _).symm)
  · intro m j
    change (sk C (n + 1)).I m at j
    have hm := (RelCWComplex.skeletonLT_I C (((n + 1 : ℕ) : ℕ∞) + 1) m).le j.2
    have hmn : m ≤ n + 1 := by
      have hh : m < (n + 1) + 1 := by
        exact_mod_cast (show (m : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) + 1 from hm)
      omega
    rcases hmn.eq_or_lt with rfl | hml
    · exact (g j.val).continuous.congr (fun t ↦ (onDisk j.val t).symm)
    · have hh : m ≤ n := by omega
      have hi : Continuous fun t : Disk m ↦ (⟨(characteristicDiskMap j.val t).val,
          skeleton_mono (by exact_mod_cast hh) (skeletonPointOfDisk j.val t).2⟩ : sk C n) :=
        (continuous_subtype_val.comp (characteristicDiskMap j.val).continuous).subtype_mk _
      exact (f.continuous.comp hi).congr (fun _ ↦ (onSk _).symm)

variable {A : Set X} [CWComplex A]

private def complexPoint {n : ℕ} (x : sk A n) : A := Set.inclusion (sk A n).subset_complex x

private def Phase (n : ℕ) (f g : C(A, Y)) :=
  {s : C(sk A n, C(I, Y)) // ∀ x, s x 0 = f (complexPoint x) ∧ s x 1 = g (complexPoint x)}

private lemma stage_zero (f g : C(A, Y)) (conn : ∀ x y : Y, Joined x y) : Nonempty
    (Phase 0 f g) := by
  let paths (x : sk A 0) := (conn (f (complexPoint x)) (g (complexPoint x))).some
  have c : Continuous (fun x ↦ (paths x).toContinuousMap) := by
    apply continuous_of_comp_characteristicDiskMap (C := (sk A 0 : Set X))
    · exact continuous_of_discreteTopology
    · intro n i
      change (sk A 0).I n at i
      have hi := (RelCWComplex.skeletonLT_I A (((0 : ℕ) : ℕ∞) + 1) n).le i.2
      have hn : n < 0 + 1 := by exact_mod_cast (show (n : ℕ∞) < ((0 : ℕ) : ℕ∞) + 1 from hi)
      obtain rfl : n = 0 := by omega
      exact continuous_of_discreteTopology
  exact ⟨⟨⟨_, c⟩, fun x ↦ ⟨(paths x).source, (paths x).target⟩⟩⟩

private lemma step (null : ∀ K : Set Y, IsCompact K → (ContinuousMap.subtypeVal K).Nullhomotopic)
    (f g : C(A, Y)) (n : ℕ) (s : Phase n f g) : ∃ t : Phase (n + 1) f g,
    ∀ x, t.val (skeletonInclusion (Nat.le_succ n) x) = s.val x := by
  let d (i : cell A (n + 1)) := characteristicDiskMap i
  let rim (i : cell A (n + 1)) : C(Sphere (n + 1), sk A n) := ⟨skeletonPointOfSphere n i,
    ((RelCWComplex.continuousOn (n + 1) i).mono sphere_subset_closedBall).domRestrict.subtype_mk _⟩
  let ends (i : cell A (n + 1)) (v : Bool) := (if v then g else f).comp (d i)
  have cut (i : cell A (n + 1)) :=
    tracks_on_disk (E := Fin (n + 1) → ℝ) (ends i) (s.val.comp (rim i))
    (fun a ↦ (s.property (rim i a)).1) (fun a ↦ (s.property (rim i a)).2) (fun b ↦ by
      let t := null (range b) (isCompact_range b.continuous)
      exact t.comp_left (⟨fun v ↦
        ⟨b v, mem_range_self v⟩, b.continuous.subtype_mk _⟩ : C(_, range b)))
  choose tracks boundary times using cut
  obtain ⟨t, old, disks⟩ := exists_extension_skeleton_succ n s.val tracks boundary
  refine ⟨⟨t, fun x ↦ ?_⟩, old⟩
  obtain ⟨a, rfl⟩ := glue_surj (C := A) n x
  rcases a with x | ⟨i, x⟩
  · change t (skeletonInclusion (Nat.le_succ n) x) 0 = _ ∧
      t (skeletonInclusion (Nat.le_succ n) x) 1 = _
    rw [old]
    exact s.property x
  · change t (skeletonPointOfDisk i x) 0 = _ ∧ t (skeletonPointOfDisk i x) 1 = _
    rw [disks]; exact times i x

private def stages (f g : C(A, Y)) (conn : ∀ x y : Y, Joined x y)
    (null : ∀ K : Set Y, IsCompact K → (ContinuousMap.subtypeVal K).Nullhomotopic) :
    (n : ℕ) → Phase n f g
  | 0 => (stage_zero f g conn).some
  | n + 1 => (step null f g n (stages f g conn null n)).choose

private lemma agree (f g : C(A, Y)) (conn : ∀ x y : Y, Joined x y)
    (null : ∀ K : Set Y, IsCompact K → (ContinuousMap.subtypeVal K).Nullhomotopic)
    {n m : ℕ} (h : n ≤ m) (x : sk A n) :
    (stages f g conn null m).val (skeletonInclusion h x) = (stages f g conn null n).val x := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact ((step null f g m (stages f g conn null m)).choose_spec
    (skeletonInclusion h x)).trans ih

private lemma joined_of_compact (null : ∀ K : Set Y, IsCompact K →
    (ContinuousMap.subtypeVal K).Nullhomotopic)
    (x y : Y) : Joined x y := by
  exact (null {x, y} ((isCompact_singleton (x := y)).insert x)).joined_apply _
    ⟨x, by simp⟩ ⟨y, by simp⟩

/-- **Maps from a CW complex to a space whose compact subsets contract in it.**
If the inclusion of every compact subset of a space is nullhomotopic, any two maps
from a classical CW complex in a Hausdorff ambient space to that space are homotopic.
There is no bound on the number or dimensions of the cells.

Source: Derived here in connection with A. Hatcher, *Algebraic Topology*, author's online
edition, §4.1, Exercise 11, pp. 358–359
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem homotopic_of_compact_null (f g : C(A, Y))
    (null : ∀ K : Set Y, IsCompact K → (ContinuousMap.subtypeVal K).Nullhomotopic) :
    f.Homotopic g := by
  let conn := joined_of_compact null
  let fs := stages f g conn null
  have covers (x : A) : ∃ n : ℕ, x.val ∈ sk A n := mem_iUnion.mp ((iUnion_skeleton_eq_complex
    (C := A)).ge x.2)
  let t (x : A) := (fs (covers x).choose).val ⟨x.val, (covers x).choose_spec⟩
  have eqn (n : ℕ) (x : sk A n) : t (complexPoint x) = (fs n).val x := by
    let y := complexPoint x; let m := (covers y).choose
    let v : sk A m := ⟨y.val, (covers y).choose_spec⟩
    change (fs m).val v = (fs n).val x
    rcases le_total m n with h | h
    · exact (agree f g conn null h v).symm
    · exact agree f g conn null h x
  have c : Continuous t := by
    apply continuous_of_comp_characteristicDiskMap t
    · exact continuous_of_discreteTopology
    · intro n i
      have h : Continuous (skeletonPointOfDisk (C := A) i) :=
        (RelCWComplex.continuousOn n i).domRestrict.subtype_mk _
      exact ((fs n).val.continuous.comp h).congr (fun u ↦ (eqn n (skeletonPointOfDisk i u)).symm)
  let H := (⟨t, c⟩ : C(A, C(I, Y))).uncurry.comp ContinuousMap.prodSwap
  exact ⟨⟨H, fun x ↦ ((fs (covers x).choose).property ⟨x.val, (covers x).choose_spec⟩).1,
    fun x ↦ ((fs (covers x).choose).property ⟨x.val, (covers x).choose_spec⟩).2⟩⟩

end CWContraction
end
