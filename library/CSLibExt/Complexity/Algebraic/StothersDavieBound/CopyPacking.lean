/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StothersDavieBound.Valuation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.NumberTheory.Bertrand

/-!
# Packings of copies of a tensor

Dot products over $\mathbb{Z}/p$ and subsets without three-term progressions; cyclic shifts of
tensors and the cyclic value `cyclicValue`; and `CopyPacking`, coordinate maps of copies of a
tensor $B$ into a tensor $A$ with labels of bounded fibres. `CopyPacking.cyclicValue_add_le`
states that the cyclic values satisfy $c(B) + 3 \log |s| \le c(A) + \log(klm)$ for a nonempty set
$s$ of copies, labels indexed by a finite type $J$ and fibre bounds $k$, $l$, $m$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.LaserMethod

open Real Filter

universe u

noncomputable section

variable {F : Type u} [Field F]

/-! ### Dot products over a prime field -/

section Hash
open Finset
variable {J E : Type} [Fintype J] {p : ℕ} [Fact p.Prime]

open scoped Classical in
/-- For a prime $p$ and $x \ne y$ in $(\mathbb{Z}/p)^J$, $p$ times the number of $w$ with
$w \cdot x = w \cdot y$ is at most the number of all $w \in (\mathbb{Z}/p)^J$. -/
private theorem card_dotProduct_eq_mul_le (x y : J → ZMod p) (hne : x ≠ y) :
    #{w | dotProduct w x = dotProduct w y} * p ≤ Fintype.card (J → ZMod p) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let B := {w : J → ZMod p | dotProduct w x = dotProduct w y}.toFinset
  let f (a : ↥B × ZMod p) := a.1.val + Pi.single i a.2
  have k (a : ↥B × ZMod p) : dotProduct (f a) (x - y) = a.2 * (x i - y i) := by
    have ha : dotProduct a.1.val x = dotProduct a.1.val y := by simpa [B] using a.1.property
    change (∑ j, (a.1.val j + (Pi.single i a.2 : J → ZMod p) j) * (x - y) j) = _
    simp only [add_mul, sum_add_distrib]
    change dotProduct a.1.val (x - y) + _ = _
    rw [dotProduct_sub, ha, sub_self, zero_add]
    simp [Pi.single_apply, ite_mul]
  have hf : Function.Injective f := by
    intro a b h
    have eq : a.2 = b.2 := mul_right_cancel₀ (sub_ne_zero.mpr hi) (by rw [← k, ← k, h])
    apply Prod.ext _ eq
    apply Subtype.ext
    unfold f at h
    rw [eq] at h
    exact add_right_cancel h
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hh
  simpa only [B, Set.toFinset_ofPred] using hh

open scoped Classical in
/-- For a prime $p$: if every $e \in s$ has $2|N(e)| \le p$ and $d(f) \ne d(e)$ for every
$f \in N(e)$, then some $w$ and some $t \subseteq s$ with $|s| \le 2|t|$ have
$w \cdot d(e) \ne w \cdot d(f)$ for every $e \in t$ and $f \in N(e)$. -/
private theorem exists_separating_dotProduct (s : Finset E) (N : E → Finset E) (d : E → J → ZMod p)
    (small : ∀ e ∈ s, 2 * (N e).card ≤ p)
    (diff : ∀ e ∈ s, ∀ f ∈ N e, d e ≠ d f) :
    ∃ (w : J → ZMod p) (t : Finset E), t ⊆ s ∧ s.card ≤ 2 * t.card ∧
      ∀ e ∈ t, ∀ f ∈ N e, dotProduct w (d e) ≠ dotProduct w (d f) := by
  let W := (univ : Finset (J → ZMod p))
  let bad (e : E) (w : J → ZMod p) := ∃ f ∈ N e, dotProduct w (d e) = dotProduct w (d f)
  have bound (e : E) (he : e ∈ s) : 2 * #{w ∈ W | bad e w} ≤ W.card := by
    let B f := W.filter (fun w => dotProduct w (d e) = dotProduct w (d f))
    have eq : W.filter (bad e) = (N e).biUnion B := by
      ext w; simp [B, W, bad]
    rw [eq]
    have hp : 0 < p := (Fact.out : p.Prime).pos
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 2 * (∑ f ∈ N e, (B f).card) * p := by gcongr; exact card_biUnion_le
      _ = 2 * ∑ f ∈ N e, (B f).card * p := by rw [mul_assoc, sum_mul]
      _ ≤ 2 * ∑ _f ∈ N e, W.card := by
        gcongr with f hf
        simpa [B, W] using card_dotProduct_eq_mul_le (d e) (d f) (diff e he f hf)
      _ ≤ W.card * p := by
        rw [sum_const, smul_eq_mul, ← mul_assoc, mul_comm W.card]
        exact Nat.mul_le_mul_right _ (small e he)
  let count (w : J → ZMod p) := (s.filter fun e => bad e w).card
  obtain ⟨w, hw, hmin⟩ := exists_min_image W count univ_nonempty
  have hs : W.card * (2 * count w) ≤ W.card * s.card := by
    calc
      _ = ∑ _ ∈ W, 2 * count w := by simp
      _ ≤ ∑ u ∈ W, 2 * count u := sum_le_sum fun u hu => Nat.mul_le_mul_left _ (hmin u hu)
      _ = ∑ e ∈ s, 2 * #{u ∈ W | bad e u} := by
        simp only [count, card_eq_sum_ones, sum_filter, ← mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ s, W.card := sum_le_sum bound
      _ = _ := by simp [mul_comm]
  have hh := Nat.le_of_mul_le_mul_left hs (show 0 < W.card from card_pos.mpr univ_nonempty)
  refine ⟨w, s.filter (fun e => ¬bad e w), filter_subset _ _, ?_, ?_⟩
  · have ht := card_filter_add_card_filter_not (s := s) (fun e => bad e w)
    unfold count at hh; omega
  · intro e he f hf h
    exact (mem_filter.mp he).2 ⟨f, hf, h⟩

/-! ### Subsets without three-term progressions -/

/-- Natural numbers $m, n < p$ with equal images in $\mathbb{Z}/p$ are equal. -/
private theorem eq_of_natCast_eq {m n : ℕ} (hm : m < p) (hn : n < p) (e : (m : ZMod p) = n) : m =
    n := by
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using congrArg ZMod.val e

/-- For a prime $p$ and $x, y : E \to \mathbb{Z}/p$, some $t \subseteq s$ with
$|s| \cdot r \le |t| p^2$, where $r$ is `rothNumberNat` at $\lfloor p/2 \rfloor$, has $x - y$
constant on $t$, and $x(e) = x(f) = x(g)$ whenever $x(e) + y(f) = x(g) + y(g)$ for $e, f, g \in t$.
-/
private theorem exists_threeAPFree_bucket (s : Finset E) (x y : E → ZMod p) :
    ∃ t ⊆ s, s.card * rothNumberNat (p / 2) ≤ t.card * (p * p) ∧
      (∀ e ∈ t, ∀ f ∈ t, x e - y e = x f - y f) ∧
      (∀ e ∈ t, ∀ f ∈ t, ∀ g ∈ t, x e + y f = x g + y g → x e = x f ∧ x f = x g) := by
  classical
  obtain ⟨a, ha, ca, free⟩ := rothNumberNat_spec (p / 2)
  let K := ZMod p × ZMod p
  let key (v : E × ℕ) : K := (x v.1 - y v.1, x v.1 - v.2)
  let fiber (k : K) := (s ×ˢ a).filter fun v => key v = k
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun k => (fiber k).card) univ_nonempty
  have big := card_le_mul_card_image_of_maps_to (s := s ×ˢ a) (t := univ) (f := key)
    (fun _ _ => mem_univ _) (fiber k).card hk
  have small (i : ℕ) (hi : i ∈ a) : i < p / 2 := mem_range.mp (ha hi)
  have proj : Set.InjOn Prod.fst (fiber k : Set (E × ℕ)) := by
    rintro ⟨e, i⟩ he ⟨f, j⟩ hf eq
    obtain ⟨h₁, h₂⟩ := mem_filter.mp he
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hf
    have hi := small i (mem_product.mp h₁).2
    have hj := small j (mem_product.mp h₃).2
    change e = f at eq; subst f
    have hh : (i : ZMod p) = j := by
      have h : x e - i = x e - j := congrArg Prod.snd (h₂.trans h₄.symm)
      exact sub_right_injective h
    exact Prod.ext rfl (eq_of_natCast_eq (by omega) (by omega) hh)
  let t := (fiber k).image Prod.fst
  have spec (e : E) (he : e ∈ t) : e ∈ s ∧ x e - y e = k.1 ∧ ∃ i ∈ a, x e - i = k.2 := by
    obtain ⟨⟨e, i⟩, h, rfl⟩ := mem_image.mp he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp h₁).1, congrArg Prod.fst h₂, i,
      (mem_product.mp h₁).2, congrArg Prod.snd h₂⟩
  refine ⟨t, fun e h => (spec e h).1, ?_, fun e he f hf => (spec e he).2.1.trans
    (spec f hf).2.1.symm, ?_⟩
  · rw [show t.card = _ from card_image_of_injOn proj]
    simpa [K, ca, ZMod.card] using big
  intro e he f hf g hg h
  obtain ⟨-, de, i, hi, ei⟩ := spec e he
  obtain ⟨-, df, j, hj, fj⟩ := spec f hf
  obtain ⟨-, dg, l, hl, gl⟩ := spec g hg
  have hi' := small _ hi
  have hj' := small _ hj
  have hl' := small _ hl
  have eq : i + j = l + l := by
    apply eq_of_natCast_eq (p := p) (by omega) (by omega)
    push_cast
    linear_combination h - ei - fj + 2 * gl + df - dg
  have ij : i = j := threeAPFree_iff_eq_right.mp free hi hl hj eq
  have jl : j = l := by omega
  subst i; subst j
  exact ⟨sub_left_injective (ei.trans fj.symm), sub_left_injective (fj.trans gl.symm)⟩

omit [Fintype J] in
/-- Let $p > 18$ be prime, and let $x, y, z : E \to \mathbb{N}^J$ have constant sum $x + y + z$,
with the entries of $x$ and $y$ at most $8$. If every $e \in s$ has $2|N(e)| \le p$, and every
$f \in N(e)$ has the same $x$, $y$ or $z$ as $e$ but not the same $x$ and $y$, then some
$t \subseteq s$ with $|s| \cdot r \le 2|t| p^2$, where $r$ is `rothNumberNat` at
$\lfloor p/2 \rfloor$, has the following property: if $x(e) = x(h)$, $y(f) = y(h)$ and $z(g) = z(h)$
for $e, f, g \in t$, then $h$ is in none of $N(e)$, $N(f)$, $N(g)$. -/
private theorem exists_isolated_subset [Finite J] (s : Finset E) (N : E → Finset E)
    (x y z : E → J → ℕ) (low : 18 < p) (small : ∀ e ∈ s, 2 * (N e).card ≤ p)
    (tight : ∀ e f : E, x e + y e + z e = x f + y f + z f)
    (bounds : ∀ e j, x e j ≤ 8 ∧ y e j ≤ 8)
    (diff : ∀ e ∈ s, ∀ f ∈ N e, (x e = x f ∨ y e = y f ∨ z e = z f) ∧
        ¬(x e = x f ∧ y e = y f)) :
    ∃ t ⊆ s, s.card * rothNumberNat (p / 2) ≤ 2 * t.card * (p * p) ∧
      ∀ e ∈ t, ∀ f ∈ t, ∀ g ∈ t, ∀ h,
        x e = x h → y f = y h → z g = z h → h ∉ N e ∧ h ∉ N f ∧ h ∉ N g := by
  have := Fintype.ofFinite J
  let X' (e : E) (j : J) : ZMod p := x e j
  let Y' (e : E) (j : J) : ZMod p := y e j
  let d (e : E) := X' e - Y' e
  have nd (e) (he : e ∈ s) (f) (hf : f ∈ N e) : d e ≠ d f := by
    intro h
    obtain ⟨same, ne⟩ := diff e he f hf
    have both (j : J) : x e j = x f j ∧ y e j = y f j := by
      have hh : (x e j : ZMod p) - y e j = (x f j : ZMod p) - y f j := congrFun h j
      have b := bounds e j
      have c := bounds f j
      have k : x e j + y f j = x f j + y e j := by
        apply eq_of_natCast_eq (p := p) (by omega) (by omega)
        push_cast
        linear_combination hh
      have eq := congrFun (tight e f) j
      simp only [Pi.add_apply] at eq
      rcases same with a | a | a <;> have ha := congrFun a j <;> omega
    exact ne ⟨funext fun j => (both j).1, funext fun j => (both j).2⟩
  obtain ⟨w, r, rs, sr, good⟩ := exists_separating_dotProduct s N d small nd
  obtain ⟨t, tr, rt, eq, ap⟩ := exists_threeAPFree_bucket r (fun e => dotProduct w (X' e))
    (fun e => dotProduct w (Y' e))
  refine ⟨t, tr.trans rs, ?_, ?_⟩
  · calc
      _ ≤ 2 * r.card * rothNumberNat (p / 2) := Nat.mul_le_mul_right _ sr
      _ = 2 * (r.card * rothNumberNat (p / 2)) := by ring
      _ ≤ 2 * (t.card * (p * p)) := Nat.mul_le_mul_left _ rt
      _ = _ := by ring
  intro e he f hf g hg h a b c
  have ex : X' e = X' h := funext fun j => by simp [X', a]
  have fy : Y' f = Y' h := funext fun j => by simp [Y', b]
  have eqs : X' h + Y' h = X' g + Y' g := by
    have hh := tight h g
    rw [← c, add_left_inj] at hh
    funext j
    simpa [X', Y'] using congrArg (Nat.cast : ℕ → ZMod p) (congrFun hh j)
  have pos := ap e he f hf g hg (by rw [ex, fy, ← dotProduct_add, eqs, dotProduct_add])
  have co : dotProduct w (d e) = dotProduct w (d h) := by
    unfold d
    rw [dotProduct_sub, dotProduct_sub, eq e he f hf, ← pos.1, ex, fy]
  have no (i : E) (hi : i ∈ t) : h ∉ N i := by
    intro hh
    apply good i (tr hi) h hh
    rw [← co]
    unfold d
    rw [dotProduct_sub, dotProduct_sub, eq i hi e he]
  exact ⟨no e he, no f hf, no g hg⟩

omit [Fact p.Prime] in
/-- If $s$ is nonempty, $18 < p \le 54K$ and $|s| \cdot r \le 2|t| p^2$, where $r$ is
`rothNumberNat` at $\lfloor p/2 \rfloor$, then $t$ is nonempty and $\log |s| \le \log |t| + \log K +
\log 324 + 4\sqrt{\log(54K)}$. -/
private theorem log_card_le_of_bucket {s t : Finset E} {K : ℝ} (hs : 0 < s.card)
    (hp : 18 < p) (hu : (p : ℝ) ≤ 54 * K) (h : s.card * rothNumberNat (p / 2) ≤ 2 * t.card *
      (p * p)) :
    0 < t.card ∧ log s.card ≤ log t.card + log K + log 324 + 4 * √(log (54 * K)) := by
  have pp : 0 < (p : ℝ) := by positivity
  have sp : 0 < (s.card : ℝ) := by positivity
  have kp : 0 < K := by linarith
  let m := p / 2
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by unfold m; omega)
  have mp' : (p : ℝ) ≤ 3 * m := by exact_mod_cast (show p ≤ 3 * m by unfold m; omega)
  have mr : (m : ℝ) ≤ p := by exact_mod_cast (show m ≤ p by unfold m; omega)
  have h₁ : (s.card : ℝ) * ((m : ℝ) * exp (-4 * √(log m))) ≤ 2 * t.card * ((p : ℝ) * p) :=
    (mul_le_mul_of_nonneg_left (Behrend.roth_lower_bound (N := m)) sp.le).trans
      (by exact_mod_cast h)
  have tp : 0 < t.card := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc] at h₁
    have ht := lt_of_lt_of_le (by positivity) h₁
    simp at ht
  refine ⟨tp, ?_⟩
  have h₂ := log_le_log (by positivity) h₁
  have h₃ := log_le_log pp mp'
  have h₄ := log_le_log pp hu
  have h₅ := sqrt_le_sqrt (log_le_log mp (mr.trans hu))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h₂
  rw [log_mul (by positivity) (by positivity)] at h₃ h₄
  rw [show (324 : ℝ) = 2 * 3 * 54 by norm_num, log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith

end Hash

open Finset

/-! ### Cyclic shifts and coordinate maps -/

/-- The cyclic shift of $A$: its coordinate types are `A.Y`, `A.Z`, `A.X`, and its coefficient at
$(a, b, c)$ is $A_{cab}$. -/
abbrev cyclicShift (A : NonzeroTensor F) : NonzeroTensor F where
  X := A.Y
  Y := A.Z
  Z := A.X
  t a b c := A.t c a b
  live := by obtain ⟨a, b, c, h⟩ := A.live; exact ⟨b, c, a, h⟩

/-- The cyclic value $v(A) + v(A') + v(A'')$ of $A$ for a valuation $v$, where $A'$ is the cyclic
shift of $A$ and $A''$ that of $A'$. -/
def cyclicValue (p : TensorValuation F) (A : NonzeroTensor F) := p.v A + p.v (cyclicShift A) + p.v
    (cyclicShift (cyclicShift A))

/-- Maps $x, y, z$ from the coordinates of $A$ to those of $B$ with
$A_{abc} = B_{x(a)\,y(b)\,z(c)}$. -/
structure CoordinateMap (A B : NonzeroTensor F) where
  /-- The map of the first coordinates. -/
  x : A.X → B.X
  /-- The map of the second coordinates. -/
  y : A.Y → B.Y
  /-- The map of the third coordinates. -/
  z : A.Z → B.Z
  eq : ∀ a b c, A.t a b c = B.t (x a) (y b) (z c)

variable {A B C D : NonzeroTensor F}

/-- The same maps, as a coordinate map between the cyclic shifts of $A$ and $B$. -/
private def CoordinateMap.shift (f : CoordinateMap A B) : CoordinateMap (cyclicShift A)
    (cyclicShift B) :=
  ⟨f.y, f.z, f.x, fun a b c => f.eq c a b⟩

/-- The product maps, from $AC$ to $BD$, of coordinate maps from $A$ to $B$ and from $C$ to $D$. -/
private def CoordinateMap.mul (f : CoordinateMap A B) (g : CoordinateMap C D) : CoordinateMap
    (A * C) (B * D) :=
  ⟨Prod.map f.x g.x, Prod.map f.y g.y, Prod.map f.z g.z,
    fun a b c => congrArg₂ (· * ·) (f.eq a.1 b.1 c.1) (g.eq a.2 b.2 c.2)⟩

variable {E J L H : Type}

/-! ### Packings of copies -/

open scoped Classical in
/-- `BoundedFibers s x K`: for every $e \in s$, at most $K$ elements $f \in s$ have $x(f) = x(e)$.
-/
def BoundedFibers (s : Finset E) (x : E → J) (K : ℝ) :=
  ∀ e ∈ s, (#{f ∈ s | x e = x f} : ℝ) ≤ K

/-- Coordinate maps from $B$ to $A$ indexed by $e \in s$, for finite sets $s \subseteq c$, with
labels $x, y, z : E \to \mathbb{N}^J$ whose entries are at most $8$, of constant sum $x + y + z$,
such that $x$ and $y$ together determine $e$ and the fibres of $x$, $y$, $z$ on $c$ are bounded by
$k$, $l$, $m$; and whenever $A$ has a nonzero coefficient at the images of coordinates of $B$ under
the first map of $e$, the second map of $f$ and the third map of $g$, for $e, f, g \in s$, some
$h \in c$ has $x(e) = x(h)$, $y(f) = y(h)$ and $z(g) = z(h)$. -/
structure CopyPacking (A B : NonzeroTensor F) (E J : Type) (k l m : ℝ) where
  /-- The indices of the copies. -/
  s : Finset E
  /-- The labelled set that contains them. -/
  c : Finset E
  sub : s ⊆ c
  /-- The first label. -/
  x : E → J → ℕ
  /-- The second label. -/
  y : E → J → ℕ
  /-- The third label. -/
  z : E → J → ℕ
  inj : ∀ e f, x e = x f → y e = y f → e = f
  tight : ∀ e f, x e + y e + z e = x f + y f + z f
  small : ∀ e j, x e j ≤ 8 ∧ y e j ≤ 8 ∧ z e j ≤ 8
  fibreX : BoundedFibers c x k
  fibreY : BoundedFibers c y l
  fibreZ : BoundedFibers c z m
  /-- The coordinate map of each copy. -/
  copy : ∀ e ∈ s, CoordinateMap B A
  cross : ∀ e he f hf g hg a b d,
    A.t ((copy e he).x a) ((copy f hf).y b) ((copy g hg).z d) ≠ 0 →
      ∃ h ∈ c, x e = x h ∧ y f = y h ∧ z g = z h

variable {k l m k' l' m' : ℝ}

/-- The packing of the cyclic shift of $B$ into that of $A$, with labels $y, z, x$ and fibre bounds
$l, m, k$. -/
private def CopyPacking.shift (r : CopyPacking A B E J k l m) : CopyPacking (cyclicShift A)
    (cyclicShift B) E J l m k where
  s := r.s
  c := r.c
  sub := r.sub
  x := r.y
  y := r.z
  z := r.x
  inj e f h h' := r.inj e f (by
    have a := r.tight e f
    rw [h, h', add_right_cancel_iff, add_right_cancel_iff] at a
    exact a) h
  tight e f := by
    rw [add_comm _ (r.x e), add_comm _ (r.x f), ← add_assoc, ← add_assoc, r.tight e f]
  small e j := ⟨(r.small e j).2.1, (r.small e j).2.2, (r.small e j).1⟩
  fibreX := r.fibreY
  fibreY := r.fibreZ
  fibreZ := r.fibreX
  copy e he := (r.copy e he).shift
  cross e he f hf g hg a b c h := by
    obtain ⟨v, hv, i, j, u⟩ := r.cross g hg e he f hf c a b h
    exact ⟨v, hv, j, u, i⟩

/-! ### Products of packings -/

/-- The label of a pair: the labels of its two components side by side, on `J ⊕ L`. -/
private abbrev joinLabel (x : E → J → ℕ) (y : H → L → ℕ) (a : E × H) : J ⊕ L → ℕ :=
  Sum.elim (x a.1) (y a.2)

/-- Two pairs have equal joined labels if and only if their first components have equal labels and
so have their second components. -/
private theorem joinLabel_eq_iff {x : E → J → ℕ} {y : H → L → ℕ} {a b : E × H} :
    joinLabel x y a = joinLabel x y b ↔ x a.1 = x b.1 ∧ y a.2 = y b.2 := by
  constructor
  · exact fun h => ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨h, g⟩; unfold joinLabel; rw [h, g]

/-- Fibre bounds $k$ for $x$ on $s$ and $l$ for $y$ on $t$ give the fibre bound $kl$ for the joined
labels on $s \times t$. -/
private theorem BoundedFibers.prod {x : E → J → ℕ} {y : H → L → ℕ} {s : Finset E} {t : Finset H}
    (a : BoundedFibers s x k) (b : BoundedFibers t y l) :
    BoundedFibers (s ×ˢ t) (joinLabel x y) (k * l) := by
  classical
  rintro ⟨e, f⟩ h
  have ha := a e (mem_product.mp h).1
  have hb := b f (mem_product.mp h).2
  simp only [joinLabel_eq_iff]
  rw [filter_product (fun i => x e = x i) (fun j => y f = y j), card_product, Nat.cast_mul]
  exact mul_le_mul ha hb (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans ha)

/-- The product of packings of $B$ into $A$ and of $D$ into $C$: a packing of $BD$ into $AC$,
indexed by pairs, with joined labels and fibre bounds $kk'$, $ll'$, $mm'$. -/
private def CopyPacking.mul (r : CopyPacking A B E J k l m) (u : CopyPacking C D H L k' l' m') :
    CopyPacking (A * C) (B * D) (E × H) (J ⊕ L) (k * k') (l * l') (m * m') where
  s := r.s ×ˢ u.s
  c := r.c ×ˢ u.c
  sub := product_subset_product r.sub u.sub
  x := joinLabel r.x u.x
  y := joinLabel r.y u.y
  z := joinLabel r.z u.z
  inj e f a b := Prod.ext (r.inj _ _ (joinLabel_eq_iff.mp a).1 (joinLabel_eq_iff.mp b).1)
    (u.inj _ _ (joinLabel_eq_iff.mp a).2 (joinLabel_eq_iff.mp b).2)
  tight e f := by
    funext j
    cases j with
    | inl i => exact congrFun (r.tight e.1 f.1) i
    | inr i => exact congrFun (u.tight e.2 f.2) i
  small e j := by cases j with
    | inl i => exact r.small e.1 i
    | inr i => exact u.small e.2 i
  fibreX := BoundedFibers.prod r.fibreX u.fibreX
  fibreY := BoundedFibers.prod r.fibreY u.fibreY
  fibreZ := BoundedFibers.prod r.fibreZ u.fibreZ
  copy e he := (r.copy e.1 (mem_product.mp he).1).mul (u.copy e.2 (mem_product.mp he).2)
  cross e he f hf g hg a b c h := by
    obtain ⟨i, hi, xi, yi, zi⟩ := r.cross _ (mem_product.mp he).1 _ (mem_product.mp hf).1
      _ (mem_product.mp hg).1 a.1 b.1 c.1 (left_ne_zero_of_mul h)
    obtain ⟨j, hj, xj, yj, zj⟩ := u.cross _ (mem_product.mp he).2 _ (mem_product.mp hf).2
      _ (mem_product.mp hg).2 a.2 b.2 c.2 (right_ne_zero_of_mul h)
    exact ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, joinLabel_eq_iff.mpr ⟨xi, xj⟩, joinLabel_eq_iff.mpr
      ⟨yi, yj⟩,
      joinLabel_eq_iff.mpr ⟨zi, zj⟩⟩

/-! ### Valuations of packed tensors -/

/-- If $K \ge 1$ bounds $k$, $l$ and $m$ and $s$ is nonempty, then $v(B) + \log |s| \le v(A) + \log
K + \log 324 + 4\sqrt{\log(54K)}$ for every valuation $v$. -/
private theorem CopyPacking.extract [Finite J] (r : CopyPacking A B E J k l m)
    (p : TensorValuation F)
    (K : ℝ) (b1 : 1 ≤ K) (kK : k ≤ K) (lK : l ≤ K) (mK : m ≤ K) (hs : 0 < r.s.card) :
    p.v B + log r.s.card ≤ p.v A + log K + log 324 + 4 * √(log (54 * K)) := by
  classical
  obtain ⟨d, prime, hd, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (⌈6 * K⌉₊ + 20) (by omega)
  have : Fact (Nat.Prime d) := ⟨prime⟩
  have hu' : (d : ℝ) ≤ 54 * K := by
    have hh : (d : ℝ) ≤ 2 * ((⌈6 * K⌉₊:ℝ) + 20) := by exact_mod_cast hu
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 6 * K by linarith)]
  let near (e f : E) := r.x e = r.x f ∨ r.y e = r.y f ∨ r.z e = r.z f
  let N e := (r.c.filter (near e)).erase e
  have small (e : E) (he : e ∈ r.s) : 2 * (N e).card ≤ d := by
    have ec := r.sub he
    have h : (N e).card ≤ #{f ∈ r.c | r.x e = r.x f} +
        (#{f ∈ r.c | r.y e = r.y f} + #{f ∈ r.c | r.z e = r.z f}) := by
      apply (card_le_card (erase_subset _ _)).trans
      unfold near
      rw [filter_or, filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have h' : (2 : ℝ) * (N e).card ≤ 6 * K := by
      have z := Nat.cast_le (α := ℝ) |>.mpr h
      rw [Nat.cast_add, Nat.cast_add] at z
      have h1 : ((N e).card : ℝ) ≤ K + (K + K) := by
        refine z.trans ?_
        convert! add_le_add ((r.fibreX e ec).trans kK)
          (add_le_add ((r.fibreY e ec).trans lK) ((r.fibreZ e ec).trans mK)) using 1
      linarith only [h1]
    have h'' : 2 * (N e).card ≤ ⌈6 * K⌉₊ := by exact_mod_cast h'.trans (Nat.le_ceil _)
    omega
  have h18 : 18 < d := by omega
  obtain ⟨t, ts, ct, clean⟩ := exists_isolated_subset r.s N r.x r.y r.z h18 small r.tight
    (fun e j => ⟨(r.small e j).1, (r.small e j).2.1⟩) (by
      intro e _ f h
      obtain ⟨hne, hf⟩ := mem_erase.mp h
      exact ⟨(mem_filter.mp hf).2, fun h => hne (r.inj e f h.1 h.2).symm⟩)
  obtain ⟨tp, card⟩ := log_card_le_of_bucket hs h18 hu' ct
  let u := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let a (i : Fin t.card) := (u i).val
  have ha (i) : a i ∈ t := (u i).property
  have ai : Function.Injective a := Subtype.val_injective.comp u.injective
  let f (i) := r.copy (a i) (ts (ha i))
  have em : RankLE (diagonalTensor F t.card tp * B) A := by
    refine rankLE_of_map (A := diagonalTensor F t.card tp * B) (B := A)
      (fun x => (f x.1).x x.2) (fun y => (f y.1).y y.2) (fun z => (f z.1).z z.2) ?_
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    change (if i = j ∧ j = k then (1 : F) else 0) * B.t x y z =
      A.t ((f i).x x) ((f j).y y) ((f k).z z)
    split
    · next h => obtain ⟨rfl, rfl⟩ := h; rw [one_mul]; exact (f _).eq _ _ _
    rw [zero_mul]
    symm
    by_contra bad
    obtain ⟨v, hv, hx, hy, hz⟩ := r.cross _ (ts (ha i)) _ (ts (ha j)) _ (ts (ha k)) x y z bad
    obtain ⟨ni, nj, nk⟩ := clean _ (ha i) _ (ha j) _ (ha k) v hx hy hz
    have same (w) (no : v ∉ N (a w)) (hh : near (a w) v) : a w = v := by
      by_contra ne; exact no (mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨hv, hh⟩⟩)
    have i1 := same i ni (.inl hx)
    have j1 := same j nj (.inr (.inl hy))
    have k1 := same k nk (.inr (.inr hz))
    exact ‹¬(i = j ∧ j = k)› ⟨ai (i1.trans j1.symm), ai (j1.trans k1.symm)⟩
  have h := p.mono em
  rw [p.mul, p.diagVal] at h
  linarith

/-- A fibre bound on a nonempty set is at least $1$. -/
private theorem BoundedFibers.one_le {s : Finset E} {x : E → J} (h : BoundedFibers s x k)
    (hs : s.Nonempty) : 1 ≤ k := by
  classical
  obtain ⟨e, he⟩ := hs
  apply le_trans _ (h e he)
  rw [Nat.one_le_cast]
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩

/-- For $n > 0$ and a valuation $v$, there is a packing of a tensor $V$ into a tensor $U$ with
$|s|^n$ copies and fibre bounds $k^n$, $l^n$, $m^n$, where $v(U) = n\,v(A)$ and $v(V) = n\,v(B)$. -/
private theorem CopyPacking.exists_pow [Finite J] (r : CopyPacking A B E J k l m)
    (p : TensorValuation F)
    (n : ℕ) (hn : 0 < n) : ∃ (U V : NonzeroTensor F) (G I : Type) (_ : Finite I)
      (u : CopyPacking U V G I (k ^ n) (l ^ n) (m ^ n)),
      u.s.card = r.s.card ^ n ∧ p.v U = n * p.v A ∧ p.v V = n * p.v B := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl, pow_one, pow_one, pow_one, pow_one, Nat.cast_one, one_mul,
      one_mul]
    exact ⟨A, B, E, J, inferInstance, r, rfl, rfl, rfl⟩
  | succ n hn ih =>
    obtain ⟨U, V, G, I, fi, u, h₁, h₂, h₃⟩ := ih
    simp only [pow_succ]
    refine ⟨_, _, _, _, inferInstanceAs (Finite (I ⊕ J)), u.mul r, ?_, ?_, ?_⟩
    · simp [CopyPacking.mul, h₁]
    · rw [p.mul, h₂, Nat.cast_succ]; ring
    · rw [p.mul, h₃, Nat.cast_succ]; ring

/-- If $K \ge 1$ bounds $k$, $l$ and $m$ and $s$ is nonempty, then
$v(B) + \log |s| \le v(A) + \log K$ for every valuation $v$. -/
private theorem CopyPacking.v_add_log_card_le [Finite J] (r : CopyPacking A B E J k l m)
    (p : TensorValuation F)
    (K : ℝ) (b1 : 1 ≤ K) (kK : k ≤ K) (lK : l ≤ K) (mK : m ≤ K) (hs : 0 < r.s.card) :
    p.v B + log r.s.card ≤ p.v A + log K := by
  have hn := (card_pos.mp hs).mono r.sub
  have kl := r.fibreX.one_le hn
  have ll := r.fibreY.one_le hn
  have ml := r.fibreZ.one_le hn
  by_contra! hh
  let d := (p.v B + log r.s.card) - (p.v A + log K)
  have dp : 0 < d := sub_pos.mpr hh
  have kp : 0 < K := by linarith
  have ln := log_nonneg b1
  obtain ⟨n, h1, h2, h3⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((eventually_gt_atTop (2 * log 324 / d)).and ((eventually_gt_atTop
    (64 * (log 54 + log K) / d ^ 2)).and (eventually_ge_atTop 1)))).exists
  have nn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  obtain ⟨U, V, G, I, fi, u, hc, ha, hb⟩ := r.exists_pow p n nn
  have h := u.extract p (K ^ n) (one_le_pow₀ b1) (by gcongr)
    (by gcongr) (by gcongr) (hc.symm ▸ pow_pos hs n)
  rw [ha, hb, hc, Nat.cast_pow, log_pow, log_pow, log_mul (by norm_num) (by positivity),
    log_pow] at h
  have pos : 0 ≤ log 54 + n * log K := by
    have := log_nonneg (by norm_num : (1 : ℝ) ≤ 54); positivity
  have a := (div_lt_iff₀ dp).mp h1
  have b := (div_lt_iff₀ (sq_pos_of_pos dp)).mp h2
  have hsq := mul_lt_mul_of_pos_left b (show 0 < (n : ℝ) by positivity)
  have c := mul_le_mul_of_nonneg_right h3 (log_nonneg (by norm_num : (1 : ℝ) ≤ 54))
  have t : 8 * √(log 54 + n * log K) < (n : ℝ) * d := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt pos]
    linarith only [hsq, c]
  unfold d at t a
  linarith only [t, a, h]

/-- If the label index type $J$ is finite and $s$ is nonempty, then for every valuation the cyclic
values satisfy $c(B) + 3 \log |s| \le c(A) + \log(klm)$. -/
theorem CopyPacking.cyclicValue_add_le [Finite J] (r : CopyPacking A B E J k l m)
    (p : TensorValuation F) (hs : 0 < r.s.card) :
    cyclicValue p B + 3 * log r.s.card ≤ cyclicValue p A + log (k * l * m) := by
  have hn := (card_pos.mp hs).mono r.sub
  have b1 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (r.fibreX.one_le hn) (r.fibreY.one_le hn)) (r.fibreZ.one_le hn)
  let u := (r.mul r.shift).mul r.shift.shift
  have card : u.s.card = r.s.card ^ 3 := by simp [u, CopyPacking.mul, CopyPacking.shift]; ring
  have h := u.v_add_log_card_le p _ b1 le_rfl (by apply le_of_eq; ring) (by apply le_of_eq; ring)
    (by rw [card]; positivity)
  rw [card, Nat.cast_pow, log_pow] at h
  simpa only [cyclicValue, p.mul, Nat.cast_ofNat] using h

end

end Cslib.Complexity.Algebraic.LaserMethod
