/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitDistancePlane.Wheel
import MathlibExt.Geometry.FiniteUnitDistanceColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Basic

/-!
# A finite unit-distance obstruction to four colors

The wheel obstruction rules out monochromatic alternate triples in every triangular lattice.
Two finite searches first constrain the color pattern two steps from the center and then,
after comparison with a rotated lattice, force a period of four. The search certificates
specify which point to try next, not the available colors. Applying the period in two
directions contradicts proper coloring, and compactness gives a finite witness.
-/

namespace EuclideanGeometry.UnitDistancePlane

private abbrev Grid := ℤ → ℤ → Fin 4

private def dirs : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

-- At a fixed point there are six possible pairs completing an alternate triple.
private def pairs : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((-2, 1), (-1, -1)), ((-1, -1), (1, -2)), ((2, -1), (1, -2)),
   ((1, 1), (2, -1)), ((1, 1), (-1, 2)), ((-1, 2), (-2, 1))]

private def Valid (f : Grid) : Prop :=
  (∀ x y, ∀ p ∈ dirs, f (x + p.1) (y + p.2) ≠ f x y) ∧
  (∀ x y, ∀ p ∈ pairs, f (x + p.1.1) (y + p.1.2) = f x y →
    f (x + p.2.1) (y + p.2.2) ≠ f x y)

private abbrev Mask := Bool × Bool × Bool × Bool × Bool × Bool

private def opposite : List Mask :=
  [(true, false, false, true, false, false), (false, true, false, false, true, false),
   (false, false, true, false, false, true)]

private def masks : List Mask :=
  [(true, true, true, true, true, true), (true, true, true, true, false, false),
   (false, true, true, true, true, false), (false, false, true, true, true, true),
   (true, false, false, true, true, true), (true, true, false, false, true, true),
   (true, true, true, false, false, true)] ++ opposite

private def apart (u v : Mask) : Bool :=
  let (a, b, c, d, e, f) := u
  let (g, h, i, j, k, l) := v
  !(a && g || b && h || c && i || d && j || e && k || f && l)

private theorem compare_masks {u v : Mask} (hu : u ∈ masks) (hv : v ∈ masks) (h : apart u v) :
    u ∈ opposite := by
  have key : masks.all (fun p => masks.all fun q => !apart p q || opposite.contains p) := by
    decide +kernel
  have hp := List.all_eq_true.mp (List.all_eq_true.mp key u hu) v hv
  simpa [h] using hp

private abbrev View := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def view (f : ℤ → ℤ → ℕ) (x y : ℤ) : View :=
  (f x y, f (x + 2) y, f x (y + 2), f (x - 2) (y + 2),
    f (x - 2) y, f x (y - 2), f (x + 2) (y - 2))

private def complete (v : View) : Bool :=
  let (i, a, b, c, d, e, f) := v
  i < 4 && a < 4 && b < 4 && c < 4 && d < 4 && e < 4 && f < 4

private def patternOf (v : View) : Mask :=
  let (i, a, b, c, d, e, f) := v
  (a == i, b == i, c == i, d == i, e == i, f == i)

private def patternAt (f : Grid) (x y : ℤ) := patternOf (view (fun u v => (f u v).val) x y)

/- A partial assignment uses four bits per site, with one bit for each color. Only
coordinates in the square `[-4,4]²` can be stored. Outside this square no bit is read. -/
private def inside (x y : ℤ) : Bool := -4 ≤ x && x ≤ 4 && -4 ≤ y && y ≤ 4

private def index (x y : ℤ) (i : ℕ) := 4 * (x + 4 + 9 * (y + 4)).toNat + i

private def mark (s : ℕ) (x y : ℤ) (i : ℕ) := s ||| (1 <<< index x y i)

private def has (s : ℕ) (x y : ℤ) (i : ℕ) : Bool := inside x y && s.testBit (index x y i)

private def Fits (f : Grid) (s : ℕ) : Prop :=
  ∀ x y i, i < 4 → has s x y i → (f x y).val = i

private theorem add_mark {f : Grid} {s : ℕ} (hs : Fits f s) {x y : ℤ} (h : inside x y) :
    Fits f (mark s x y (f x y).val) := by
  intro a b i hi hb
  simp only [has, mark, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨hab, h' | h'⟩
  · exact hs a b i hi (Bool.and_eq_true _ _ |>.mpr ⟨hab, h'⟩)
  · simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hab h
    unfold index at h'
    have hi' := (f x y).isLt
    obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by omega
    omega

private def lookup (s : ℕ) (x y : ℤ) :=
  if has s x y 0 then 0 else if has s x y 1 then 1 else
  if has s x y 2 then 2 else if has s x y 3 then 3 else 4

private theorem lookup_eq {f : Grid} {s : ℕ} (hs : Fits f s) (x y : ℤ)
    (h : decide (lookup s x y < 4) = true) : lookup s x y = (f x y).val := by
  have h := of_decide_eq_true h
  unfold lookup at h ⊢
  split_ifs at h ⊢ <;> first | exact (hs _ _ _ (by decide) (by assumption)).symm | omega

private theorem view_eq {f : Grid} {s : ℕ} (hs : Fits f s) (x y : ℤ)
    (h : complete (view (lookup s) x y)) :
    patternOf (view (lookup s) x y) = patternAt f x y := by
  simp only [complete, view, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  unfold patternAt view
  rw [lookup_eq hs _ _ h₀, lookup_eq hs _ _ h₁, lookup_eq hs _ _ h₂, lookup_eq hs _ _ h₃,
    lookup_eq hs _ _ h₄, lookup_eq hs _ _ h₅, lookup_eq hs _ _ h₆]

private def blocked (s : ℕ) (x y : ℤ) (i : ℕ) : Bool :=
  dirs.any (fun p => has s (x + p.1) (y + p.2) i) ||
    pairs.any fun p => has s (x + p.1.1) (y + p.1.2) i && has s (x + p.2.1) (y + p.2.2) i

private theorem unblocked {f : Grid} {s : ℕ} (hf : Valid f) (hs : Fits f s) (x y : ℤ) :
    blocked s x y (f x y).val = false := by
  simp only [blocked, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true]
  exact ⟨fun p hp h => hf.1 x y p hp (Fin.ext (hs _ _ _ (f x y).isLt h)),
    fun p hp h => hf.2 x y p hp (Fin.ext (hs _ _ _ (f x y).isLt h.1))
      (Fin.ext (hs _ _ _ (f x y).isLt h.2))⟩

/- The search reads a byte stream in preorder. Zero requests a check of the conclusion;
1 through 81 select a site, and a byte above 100 requests a check of an impossible
opposite pair pattern at that site. Each recursive call returns the unused stream.
Zero as a return value signals failure and propagates through every subsequent branch. -/
private def terminal (strong : Bool) (s : ℕ) : Bool :=
  if strong then has s 4 0 0 else
    let v := view (lookup s) 0 0
    complete v && masks.contains (patternOf v)

private def impossible (strong : Bool) (s : ℕ) (x y : ℤ) : Bool :=
  let v := view (lookup s) x y
  strong && complete v && !opposite.contains (patternOf v)

private def search (strong : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, s, w =>
    let b := w &&& 255
    let rest := w >>> 8
    let n := b % 100 - 1
    let x := (↑(n % 9) : ℤ) - 4
    let y := (↑(n / 9) : ℤ) - 4
    if b == 0 then if terminal strong s then rest else 0
    else if 100 < b then if impossible strong s x y then rest else 0
    else if inside x y then
      [0, 1, 2, 3].foldl (fun r i => if r == 0 || blocked s x y i then r else
        search strong fuel (mark s x y i) r) rest
    else 0

private theorem fold_zero (g : ℕ → ℕ → ℕ) (hg : ∀ i, g 0 i = 0) {i : ℕ} (hi : ∀ w, g w i = 0)
    (l : List ℕ) (w : ℕ) (h : w = 0 ∨ i ∈ l) : l.foldl g w = 0 := by
  induction l generalizing w with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl (hg _)
    · exact Or.inl (hi _)
    · exact Or.inr h

private def Result (strong : Bool) (f : Grid) : Prop :=
  if strong then f 4 0 = 0 else patternAt f 0 0 ∈ masks

private theorem search_sound {f : Grid} (hf : Valid f) (strong : Bool)
    (hop : strong → ∀ x y, patternAt f x y ∈ opposite) (fuel s w : ℕ) (hs : Fits f s)
    (h : ¬Result strong f) : search strong fuel s w = 0 := by
  induction fuel generalizing s w with
  | zero => rfl
  | succ fuel ih =>
    have fail : terminal strong s = false := by
      cases strong
      · simp only [terminal, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_imp]
        intro e
        rw [view_eq hs _ _ e]
        simpa [Result] using h
      · simp only [terminal, ↓reduceIte]
        apply Bool.eq_false_iff.mpr
        exact fun he => h (by simpa [Result] using (Fin.ext (hs 4 0 0 (by decide) he) : f 4 0 = 0))
    have live (x y : ℤ) : impossible strong s x y = false := by
      apply Bool.eq_false_iff.mpr
      intro hbad
      simp only [impossible, Bool.and_eq_true, Bool.not_eq_true'] at hbad
      obtain ⟨⟨e, hv⟩, hm⟩ := hbad
      rw [view_eq hs _ _ hv] at hm
      simp [hop e x y] at hm
    simp only [search, fail, live, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    split
    · rfl
    split
    · rename_i hx
      generalize (↑(((w &&& 255) % 100 - 1) % 9) : ℤ) - 4 = x at hx ⊢
      generalize (↑(((w &&& 255) % 100 - 1) / 9) : ℤ) - 4 = y at hx ⊢
      refine fold_zero _ ?_ (i := (f x y).val) ?_ _ _ ?_
      · intro i
        simp
      · intro r
        split
        · rename_i he
          simpa [unblocked hf hs] using he
        · exact ih _ _ (add_mark hs hx)
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · rfl

private def initial : ℕ := mark (mark (mark 0 0 0 0) 1 0 1) 0 1 2

private theorem initial_fits {f : Grid} (h₀ : f 0 0 = 0) (h₁ : f 1 0 = 1) (h₂ : f 0 1 = 2) :
    Fits f initial := by
  have h : Fits f 0 := by simp [Fits, has]
  have u := add_mark h (x := 0) (y := 0) (by decide)
  have v := add_mark u (x := 1) (y := 0) (by decide)
  have w := add_mark v (x := 0) (y := 1) (by decide)
  rw [h₀, h₁, h₂] at w
  exact w

set_option linter.style.longLine false in
private def patch3 : ℕ := 0x01002c343c002c343c440e161e002c343c002c343c440e161e2623432b33002c343c002c343c440e161e002c343c002c343c440e161e2623432b333b1a110f1042412f38221917181f221918002c343c002c343c440e161e002c343c002c343c440e161e26230f10111a432f3841422b331a11100f002c343c002c343c44231a11100f0e161e002c343c002c343c44231a11100e0f161e26434241384241382f2b333b221918171f273a393a393020211f300011100f0011100f0e4443420011100f0011100f0e444342411a1619180011100f0011100f0e4443420011100f0011100f0e444342411a16191817232c3c341e38262f222b3b333a0011100f0011100f0e4443420011100f0011100f0e444342413c342c1a2316382f261e3b332b1922182b22331e2f00111a232c343c2c23343c44100f00443c342c23111a100f0e43420011100f0011100f0e1a232c34443c434241161e382f2619222b333b18173a391f302721382f3b333a002c343c002c343c440e161e002c343c002c343c440e161e2623111a0f104341422b192233100f2b22002c231a002c231a11343c002c111a23343c444342002c231a002c231a1134443c4342410e161e002c231a002c231a11343c002c111a23343c444342002c231a002c231a1134443c4342410e161e260f102b2219333b2f383a3917181f0011100f0011100f0e4443420011100f0011100f0e444342412c1a233c3416261e2b192218343c0f2b22002c231a002c231a11444342002c231a002c231a1144434241100e0f161e002c23111a100f002c231a002c231a11100f0e444342002c23111a100f002c231a002c231a11100f0e44434241161e263c342b22191817382f3b333a231a43422b33002c343c002c343c4411100f002c343c002c343c4411100f0e434142382f002c343c002c343c4411100f002c343c002c343c4411100f0e43420011100f0011100f0e2c34443c434241382f261a232b333b161e192218002c343c002c343c4411100e0f161e002c343c002c343c4411100f002c343c002c343c4411100f0e161e264138002c343c002c343c4411100f002c343c002c343c4411100f0e16261e41382f231a43422b192233002c231a002c231a11444342002c231a002c231a11444342410e161e002c231a002c231a11444342002c231a002c231a11444342410e161e2638002c231a002c231a11440e43164142261e382f34103c0f2b22002c231a002c231a11343c002c111a23343c444342002c231a002c231a1134443c434241100e0f161e002c343c002c343c4423111a100f002c231a002c231a11343c002c111a23343c44100f0e4342002c23111a100f002c231a002c231a11100f0e34443c434241161e2638002c343c002c343c4423111a100f002c231a002c231a11343c002c111a23343c44100f0e43164142261e382f2b2219333b18173a391f27161e19221843422b192233002c231a002c231a1141382f002c231a002c231a1141382f263410443c0e0f2b22002c343c002c343c4423111a100f002c231a002c231a11343c002c111a23343c44100f0e41382f002c343c002c343c4423111a100f002c231a002c231a11343c002c111a23343c44100f0e41382f262b22194243333b1e161817393a271f3021202818171f333b3a002c231a002c231a1141382f002c231a002c231a1141382f2634104243443c1e160e0f2b22002c231a002c231a1134103c0f440e43164142261e383c444342002c231a002c231a11343c44434241100f0e161e0f0e161e26382f2b2219333b3a3918171f27002c231a002c231a1141382f002c231a002c231a1141382f2634102b22002c231a002c231a1141382f002c231a002c231a1141382f2634102b22193c0f440e42431e1633183b17393a271f30212021202831

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Evaluate the full branching search for this patch in the kernel.
private theorem checked3 : search false 64 initial patch3 = 1 := by decide +kernel

set_option linter.style.longLine false in
private def patch4 : ℕ := 0x018c161e96343c8b151d9f3d45002d353d454d050d151d25244c2c343c44062e0e161e261b4b23432b338d2b333b120907084a4937401a110f1042412f38221917181f2219188d2b338d2b333b221918171f273a393a393020211f30002d3d351d37252e232c3c341e38262f222b3b333a8d3b332b1922182b22338d19222b333b18173a391f302721382f3b333a8c161e8c161e261b091207084b494a374023111a0f104341422b1922338d2b228d2b2219333b2f383a3917181f002d1b243d3515251d372e2c1a233c3416261e2b1922188d2b228d2b22191817382f3b333a8d2b338d2b333b161e1922188d2b1922338d2b228d2b2219333b18173a391f27161e1922188d2b1922338c382f8c382f263d074d4505064b4c150d3410443c0e0f2b228d2b22194243333b1e161817393a271f3021202818171f333b3a8d2b228d2b2219333b3a3918171f278c382f85231a8b372e7d1b12002d241b12094940372e2535082c231a114a1d41382f263d0734102b228d2b221945064d054b4c150d3c0f440e42431e1633183b17393a271f30212021202831

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Evaluate the full branching search for this patch in the kernel.
private theorem checked4 : search true 64 initial patch4 = 1 := by decide +kernel

private theorem palette (a b c : Fin 4) (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) :
    ∃ e : Equiv.Perm (Fin 4), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let u := Equiv.swap a 0
  let v := u.trans (Equiv.swap (u b) 1)
  have hu : u a = 0 := Equiv.swap_apply_left _ _
  have h₀ : v a = 0 := by
    rw [show v a = Equiv.swap (u b) 1 (u a) from rfl,
      Equiv.swap_apply_of_ne_of_ne (u.injective.ne hab.symm) (by rw [hu]; decide), hu]
  have h₁ : v b = 1 := Equiv.swap_apply_left _ _
  refine ⟨v.trans (Equiv.swap (v c) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (v.injective.ne hac.symm)
      (by rw [h₀]; decide), h₀]
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (v.injective.ne hbc.symm)
      (by rw [h₁]; decide), h₁]

private theorem normalize {f : Grid} (hf : Valid f) :
    ∃ e : Equiv.Perm (Fin 4), Valid (fun x y => e (f x y)) ∧
      Fits (fun x y => e (f x y)) initial ∧ e (f 0 0) = 0 := by
  have h₁ : f 1 0 ≠ f 0 0 := by simpa using hf.1 0 0 (1, 0) (by decide)
  have h₂ : f 0 1 ≠ f 0 0 := by simpa using hf.1 0 0 (0, 1) (by decide)
  have h₃ : f 0 1 ≠ f 1 0 := by simpa using hf.1 1 0 (-1, 1) (by decide)
  obtain ⟨e, ha, hb, hc⟩ := palette _ _ _ h₁ h₂ h₃
  refine ⟨e, ⟨?_, ?_⟩, initial_fits ha hb hc, ha⟩
  · exact fun x y p hp => e.injective.ne (hf.1 x y p hp)
  · exact fun x y p hp h => e.injective.ne (hf.2 x y p hp (e.injective h))

private theorem relabel (f : Grid) (e : Equiv.Perm (Fin 4)) (x y : ℤ) :
    patternAt (fun u v => e (f u v)) x y = patternAt f x y := by
  have he (a b : Fin 4) : ((e a).val == (e b).val) = (a.val == b.val) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.val_inj, Fin.val_inj, e.injective.eq_iff]
  simp only [patternAt, patternOf, view, he]

private theorem mask_mem {f : Grid} (hf : Valid f) : patternAt f 0 0 ∈ masks := by
  obtain ⟨e, hv, hs, _⟩ := normalize hf
  rw [← relabel f e]
  by_contra hn
  have h := search_sound hv false (by simp) 64 initial patch3 hs hn
  rw [checked3] at h
  contradiction

private theorem period {f : Grid} (hf : Valid f)
    (hop : ∀ x y, patternAt f x y ∈ opposite) : f 4 0 = f 0 0 := by
  obtain ⟨e, hv, hs, he⟩ := normalize hf
  apply e.injective
  rw [he]
  by_contra hn
  have h := search_sound hv true (fun _ x y => by rw [relabel]; exact hop x y)
    64 initial patch4 hs hn
  rw [checked4] at h
  contradiction

/- Work with colorings pulled back to Cartesian coordinates. Changing the origin and
rotating the axes preserve the only hypothesis on the coloring. -/
open Real

private abbrev Paint := ℝ → ℝ → Fin 4

private def Proper (f : Paint) : Prop :=
  ∀ x y u v, (x - u) ^ 2 + (y - v) ^ 2 = 1 → f x y ≠ f u v

private noncomputable def shift (f : Paint) (x y : ℝ) : Paint := fun u v => f (x + u) (y + v)

private noncomputable def rot (f : Paint) (a b : ℝ) : Paint :=
  fun x y => f (a * x - b * y) (b * x + a * y)

private theorem shift_proper {f : Paint} (hf : Proper f) (x y : ℝ) : Proper (shift f x y) := by
  exact fun u v s t h => hf _ _ _ _ (by simpa only [add_sub_add_left_eq_sub] using h)

private theorem rot_proper {f : Paint} (hf : Proper f) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    Proper (rot f a b) := by
  intro x y u v he
  apply hf
  linear_combination ((x - u) ^ 2 + (y - v) ^ 2) * h + he

private noncomputable def point (f : Paint) (a b c d : ℤ) :=
  f ((a + b * √33) / 12) ((c * √3 + d * √11) / 12)

private theorem point_ne {f : Paint} (hf : Proper f) (a b c d x y z t : ℤ)
    (h : (a - x) * (a - x) + 33 * (b - y) * (b - y) + 3 * (c - z) * (c - z) +
      11 * (d - t) * (d - t) = 144 ∧ (a - x) * (b - y) + (c - z) * (d - t) = 0) :
    point f a b c d ≠ point f x y z t := by
  have e : ((a : ℝ) - x) * (a - x) + 33 * (b - (y : ℝ)) * (b - y) +
      3 * (c - (z : ℝ)) * (c - z) + 11 * (d - (t : ℝ)) * (d - t) = 144 := by
    exact_mod_cast h.1
  have g : ((a : ℝ) - x) * (b - (y : ℝ)) + (c - (z : ℝ)) * (d - (t : ℝ)) = 0 := by
    exact_mod_cast h.2
  have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₁₁ : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h₃₃ : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hh : √3 * √11 = √33 := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  apply hf
  linear_combination (e + (b - (y : ℝ)) ^ 2 * h₃₃ + (c - (z : ℝ)) ^ 2 * h₃ +
    (d - (t : ℝ)) ^ 2 * h₁₁ + 2 * √33 * g + 2 * (c - (z : ℝ)) * (d - (t : ℝ)) * hh) / 144

private noncomputable def grid (f : Paint) : Grid := fun x y =>
  f (x + (y : ℝ) / 2) (y * √3 / 2)

private theorem wheel {f : Paint} (hf : Proper f) :
    grid f (-1) 1 = grid f 1 0 → grid f 0 (-1) ≠ grid f 1 0 := by
  have hp := point_ne hf
  have h₁ := hp 12 0 0 0 0 0 0 0 (by decide)
  have h₂ := hp 6 0 6 0 0 0 0 0 (by decide)
  have h₃ := hp 6 0 6 0 12 0 0 0 (by decide)
  obtain ⟨e, ha, hb, hc⟩ := palette _ _ _ h₁ h₂ h₃
  intro h h'
  refine Wheel.obstruction (fun a b c d => e (point f a b c d))
    (fun a b c d x y z t he => e.injective.ne (hp a b c d x y z t he)) ha hb ?_ ?_ hc
  · rw [← hb]
    apply congrArg e
    convert h using 1 <;> unfold point grid <;> push_cast <;> congr 1 <;> ring
  · rw [← hb]
    apply congrArg e
    convert h' using 1 <;> unfold point grid <;> push_cast <;> congr 1 <;> ring

private noncomputable def centered (f : Paint) (x y : ℤ) := shift f (x + (y : ℝ) / 2) (y * √3 / 2)

private theorem grid_centered (f : Paint) (x y u v : ℤ) :
    grid (centered f x y) u v = grid f (x + u) (y + v) := by
  unfold grid centered shift
  push_cast
  congr 1 <;> ring

private theorem grid_reverse (f : Paint) (x y : ℤ) :
    grid (rot f (-1) 0) x y = grid f (-x) (-y) := by
  unfold grid rot
  push_cast
  congr 1 <;> ring

private theorem valid_grid {f : Paint} (hf : Proper f) : Valid (grid f) := by
  constructor
  · intro x y p hp
    rw [← grid_centered, show grid f x y = grid (centered f x y) 0 0 by simp [grid_centered]]
    apply shift_proper hf
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [div_pow, Real.sq_sqrt]
  · have h (x y : ℤ) := wheel (f := centered f x y) (shift_proper hf _ _)
    have k (x y : ℤ) := wheel (rot_proper (f := centered f x y) (shift_proper hf _ _)
      (a := -1) (b := 0) (by norm_num))
    simp only [grid_reverse, grid_centered] at h k
    intro x y p hp
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h₁ := h (x - 1) y
    have h₂ := k x (y - 1)
    have h₃ := h (x + 1) (y - 1)
    have h₄ := k (x + 1) y
    have h₅ := h x (y + 1)
    have h₆ := k (x - 1) (y + 1)
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> grind

/- Turning the lattice about its center separates corresponding points of radius two
by one unit. A pair of admissible masks with disjoint supports must each mark precisely
two opposite sites. -/
private noncomputable def turned (f : Paint) := rot f (7 / 8) (√15 / 8)

private theorem turned_proper {f : Paint} (hf : Proper f) : Proper (turned f) := by
  apply rot_proper hf
  norm_num [div_pow, Real.sq_sqrt]

private theorem turned_ne {f : Paint} (hf : Proper f) (x y : ℝ) (h : x ^ 2 + y ^ 2 = 4) :
    f x y ≠ turned f x y := by
  apply hf
  have e : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  linear_combination ((x ^ 2 + y ^ 2) * e + 16 * h) / 64

private theorem masks_apart {f : Paint} (hf : Proper f) :
    apart (patternAt (grid f) 0 0) (patternAt (grid (turned f)) 0 0) := by
  have aux (x y : ℤ) (h : ((x : ℝ) + y / 2) ^ 2 + ((y : ℝ) * √3 / 2) ^ 2 = 4) :
      ((grid f x y).val == (grid f 0 0).val) = true →
      ((grid (turned f) x y).val == (grid (turned f) 0 0).val) = false := by
    intro he
    apply Bool.eq_false_iff.mpr
    intro he'
    have hc : grid f 0 0 = grid (turned f) 0 0 := by simp [grid, turned, rot]
    exact turned_ne hf _ _ h ((Fin.ext (beq_iff_eq.mp he)).trans
      (hc.trans (Fin.ext (beq_iff_eq.mp he')).symm))
  simp only [apart, patternAt, patternOf, view, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_imp]
  refine ⟨⟨⟨⟨⟨aux _ _ ?_, aux _ _ ?_⟩, aux _ _ ?_⟩, aux _ _ ?_⟩, aux _ _ ?_⟩, aux _ _ ?_⟩ <;>
    norm_num [div_pow, mul_pow, Real.sq_sqrt]

private theorem period_four {f : Paint} (hf : Proper f) : f 4 0 = f 0 0 := by
  have hop (x y : ℤ) : patternAt (grid f) x y ∈ opposite := by
    have h : Proper (centered f x y) := shift_proper hf _ _
    have hv := compare_masks (mask_mem (valid_grid h))
      (mask_mem (valid_grid (turned_proper h))) (masks_apart h)
    simpa [patternAt, view, grid_centered, sub_eq_add_neg] using hv
  simpa [grid] using period (valid_grid hf) hop

private theorem no_paint {f : Paint} (hf : Proper f) : False := by
  have h₁ : (1 / 8 : ℝ) ^ 2 + (√63 / 8) ^ 2 = 1 := by norm_num [div_pow, Real.sq_sqrt]
  have h₂ : (-1 / 8 : ℝ) ^ 2 + (√63 / 8) ^ 2 = 1 := by norm_num [div_pow, Real.sq_sqrt]
  have e₁ := period_four (rot_proper hf h₁)
  have e₂ := period_four (rot_proper (shift_proper hf 1 0) h₂)
  norm_num [rot, shift] at e₁ e₂
  exact hf 0 0 1 0 (by norm_num) (e₁.symm.trans e₂)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem no_coloring (c : Plane → Fin 4)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) : False := by
  apply no_paint (f := fun x y => c (WithLp.toLp 2 ![x, y]))
  intro x y u v he
  apply hc
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, one_pow]
  exact he

end EuclideanGeometry.UnitDistancePlane

open EuclideanGeometry.UnitDistancePlane

namespace MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFiveWanted

/-!
Source: Aubrey D. N. J. de Grey, *The chromatic number of the plane is at least 5*,
*Geombinatorics* 28 (2018), no. 1, 18–31,
https://geombinatorics.uccs.edu/archive/index.php/home/issue/view/109; author's corrected
manuscript arXiv:1804.02385v2, https://arxiv.org/abs/1804.02385v2.

The graph is finite (on `Fin n`), which makes the existence claim stronger. Its unit-distance
embedding is Mathlib's `SimpleGraph.UnitDistEmbedding`: an injective placement of the vertices
in the Euclidean plane in which every edge joins points at distance one, with no condition on
non-edges. Nonemptiness needs no separate hypothesis since the empty graph is 4-colorable.
-/

@[expose] public def finiteUnitDistanceObstructionNotFourColorable : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n))
    (_ : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))), ¬ G.Colorable 4

/--
There is a finite graph `N` with a unit-distance embedding into the Euclidean plane (an injective
placement of its vertices in which every edge joins points at distance one) that admits no proper
vertex coloring with four colors.
De Grey (2018) proved this; it shows that the chromatic number of the plane is at least five.

Source: Aubrey D. N. J. de Grey, *The chromatic number of the plane is at least 5*,
*Geombinatorics* 28 (2018), no. 1, 18–31,
https://geombinatorics.uccs.edu/archive/index.php/home/issue/view/109; author's corrected
manuscript arXiv:1804.02385v2, https://arxiv.org/abs/1804.02385v2.
-/
public theorem finiteUnitDistanceObstructionNotFourColorable_holds :
    finiteUnitDistanceObstructionNotFourColorable := by
  classical
  obtain ⟨S, hS⟩ := Classical.not_forall.mp
    (mt (EuclideanGeometry.unitDistanceColorable_iff_forall_finite 4).mpr
      (fun ⟨c, hc⟩ => no_coloring c hc))
  obtain ⟨hfin, hbad⟩ := Classical.not_imp.mp hS
  let := hfin.fintype
  let e := Fintype.equivFin S
  let p : Fin (Fintype.card S) ↪ Plane := ⟨fun v => (e.symm v).val,
    Subtype.val_injective.comp e.symm.injective⟩
  let G : SimpleGraph (Fin (Fintype.card S)) :=
    { Adj := fun x y => dist (p x) (p y) = 1
      symm := ⟨by intro x y h; rwa [dist_comm]⟩
      loopless := ⟨by intro x; simp⟩ }
  refine ⟨_, G, ⟨p, fun h => h⟩, ?_⟩
  rintro ⟨c⟩
  apply hbad
  refine ⟨fun x => c (e x), fun x y h => c.valid ?_⟩
  change dist (e.symm (e x)).val (e.symm (e y)).val = 1
  simpa using h

end MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFiveWanted
