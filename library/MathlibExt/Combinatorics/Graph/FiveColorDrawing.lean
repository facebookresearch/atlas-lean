/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Drawings with distinct horizontal coordinates

A straight-line planar graph on a nonempty finite vertex type has a drawing whose vertices have
pairwise distinct horizontal coordinates (`MetaMathlibExt.FiveColor.drawing_of_planar`). Along a
vertical line, the edges of such a drawing are ordered by the heights of their supporting lines,
and two edges can have the same height only at a common endpoint. The signed vertical ray count
`rayEdge` of an edge changes, along a segment that does not meet the edge, by the difference of the
two endpoint terms `cut` (`MetaMathlibExt.FiveColor.edge_diff`). These facts are used by the proof
of the five-color theorem (`MetaMathlibExt.five_color_theorem`) and by the proof that planar
bipartite graphs are 3-choosable (Erdős problem 630).
-/

@[expose] public section

open SimpleGraph

namespace MetaMathlibExt

namespace FiveColor

/-- **Planarity is inherited along injective homomorphisms.** Let $G$ and $H$ be simple graphs on
vertex types $V$ and $W$, and let $\varphi : G \to H$ be a graph homomorphism that is injective on
vertices. If $H$ is straight-line planar (`SimpleGraph.IsPlanar`), then so is $G$.

Source: derived here. -/
theorem planar_of_injective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.IsPlanar) (φ : G →g H) (hφ : Function.Injective φ) : G.IsPlanar := by
  rcases h with he | ⟨f, hf, hne, hc⟩
  · exact Or.inl fun hv ↦ he (hv.map φ)
  · refine Or.inr ⟨f ∘ φ, hf.comp hφ, ?_, ?_⟩
    · intro a b ha
      exact hne (φ.map_rel ha)
    · intro a b c d hab hcd hp
      apply hc (φ.map_rel hab) (φ.map_rel hcd)
      intro he
      apply hp
      ext i
      have hi : φ i ∈ ({φ a, φ b} : Set W) ↔ φ i ∈ ({φ c, φ d} : Set W) := by rw [he]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hφ.eq_iff] using hi

/-! ### Drawings with distinct horizontal coordinates -/

section

/-- **Drawing with distinct horizontal coordinates.** For a simple graph $G$ on a vertex type $V$, a
`Drawing G` assigns to each vertex $v$ a point $p(v) \in \mathbb{R}^2$ such that the horizontal
coordinates of the points $p(v)$ are pairwise distinct and, for any edges $ab$ and $cd$ of $G$ with
$\{a, b\} \ne \{c, d\}$, every common point of the closed segments from $p(a)$ to $p(b)$ and from
$p(c)$ to $p(d)$ lies in $\{p(a), p(b)\} \cap \{p(c), p(d)\}$.

Source: derived here. -/
structure Drawing {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  xinj : Function.Injective fun v ↦ (point v).1
  meet : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → ({a, b} : Set V) ≠ {c, d} →
    Segment (point a) (point b) ∩ Segment (point c) (point d) ⊆
      ({point a, point b} : Set (ℝ × ℝ)) ∩ {point c, point d}

/-- For a drawing $D$ of a simple graph (`Drawing`) and a vertex $v$, `D.x v` is the horizontal
coordinate $x_v$ of the point of $v$.

Source: derived here. -/
abbrev Drawing.x {V : Type*} {G : SimpleGraph V} (D : Drawing G) (v : V) : ℝ := (D.point v).1

/-- For a drawing $D$ of a simple graph (`Drawing`) and a vertex $v$, `D.y v` is the vertical
coordinate $y_v$ of the point of $v$.

Source: derived here. -/
abbrev Drawing.y {V : Type*} {G : SimpleGraph V} (D : Drawing G) (v : V) : ℝ := (D.point v).2

private def shear (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + k * p.2, p.2)

private theorem shear_inj (k : ℝ) : Function.Injective (shear k) := by
  intro p q h
  have hy := congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  change p.2 = q.2 at hy
  change p.1 + k * p.2 = q.1 + k * q.2 at hx
  rw [hy] at hx
  exact Prod.ext (add_right_cancel hx) hy

private theorem shear_segment (k : ℝ) {a b p : ℝ × ℝ} :
    shear k p ∈ Segment (shear k a) (shear k b) ↔ p ∈ Segment a b := by
  constructor <;> rintro ⟨t, ht0, ht1, hx, hy⟩ <;> refine ⟨t, ht0, ht1, ?_, hy⟩
  · change p.1 + k * p.2 = a.1 + k * a.2 + t * (b.1 + k * b.2 - (a.1 + k * a.2)) at hx
    have hy' : p.2 = a.2 + t * (b.2 - a.2) := hy
    rw [hy'] at hx
    linear_combination hx
  · change p.1 + k * p.2 = a.1 + k * a.2 + t * (b.1 + k * b.2 - (a.1 + k * a.2))
    exact (by rw [hx, hy]; ring)

private theorem shear_surj (k : ℝ) : Function.Surjective (shear k) := by
  intro p
  exact ⟨(p.1 - k * p.2, p.2), Prod.ext (sub_add_cancel _ _) rfl⟩

/-- **Planar graphs have drawings with distinct horizontal coordinates.** Every straight-line planar
simple graph (`SimpleGraph.IsPlanar`) on a nonempty finite vertex type has a drawing with pairwise
distinct horizontal coordinates (`Drawing`).

Source: derived here, by a horizontal shear of a straight-line planar drawing. -/
theorem drawing_of_planar {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPlanar) : Nonempty (Drawing G) := by
  classical
  rcases hG with h | ⟨f, hf, _, hm⟩
  · exact (h inferInstance).elim
  let : Fintype V := Fintype.ofFinite V
  let bad : V × V → ℝ := fun (u, v) ↦ ((f v).1 - (f u).1) / ((f u).2 - (f v).2)
  let s : Finset ℝ := Finset.univ.image bad
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  let k := s.max' hs + 1
  have hk : k ∉ s := fun hm' ↦ (not_le_of_gt (lt_add_one _) (Finset.le_max' s k hm'))
  refine ⟨⟨shear k ∘ f, ?_, ?_⟩⟩
  · intro u v h
    change (f u).1 + k * (f u).2 = (f v).1 + k * (f v).2 at h
    by_cases hy : (f u).2 = (f v).2
    · rw [hy] at h
      exact hf (Prod.ext (add_right_cancel h) hy)
    · exfalso
      apply hk
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr hy)).2 (by linear_combination -h)
  · intro a b c d hab hcd hn p hp
    obtain ⟨q, rfl⟩ := shear_surj k p
    have hq := hm hab hcd hn ⟨(shear_segment k).1 hp.1, (shear_segment k).1 hp.2⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Function.comp_apply, (shear_inj k).eq_iff] at hq ⊢
    exact hq

section Lines

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- For a drawing $D$ (`Drawing`) and vertices $a, b$, `D.slope a b` is the real number
$s_{ab} = (y_b - y_a)/(x_b - x_a)$, where $x_v$ and $y_v$ are the coordinates of the point of $v$
and division by $0$ gives $0$.

Source: derived here. -/
noncomputable def Drawing.slope (a b : V) : ℝ := (D.y b - D.y a) / (D.x b - D.x a)

/-- For a drawing $D$ (`Drawing`), vertices $a, b$ and $t \in \mathbb{R}$, `D.height a b t` is the
real number $h_{ab}(t) = y_a + (t - x_a)\, s_{ab}$, where $x_v$ and $y_v$ are the coordinates of the
point of $v$ and $s_{ab}$ is `D.slope a b`. For $a \ne b$ it is the height at abscissa $t$ of the
line through the points of $a$ and $b$.

Source: derived here. -/
noncomputable def Drawing.height (a b : V) (t : ℝ) : ℝ := D.y a + (t - D.x a) * D.slope a b

/-- For a drawing $D$ (`Drawing`) and vertices $a, b$, $h_{ab}(x_a) = y_a$, where $x_v$ and $y_v$
are the coordinates of the point of $v$ and $h_{ab}$ is `D.height a b`.

Source: derived here. -/
@[simp] theorem Drawing.height_left (a b : V) : D.height a b (D.x a) = D.y a := by
  simp [Drawing.height]

/-- For a drawing $D$ (`Drawing`) and vertices $a \ne b$, $h_{ab}(x_b) = y_b$, where $x_v$ and $y_v$
are the coordinates of the point of $v$ and $h_{ab}$ is `D.height a b`.

Source: derived here. -/
@[simp] theorem Drawing.height_right {a b : V} (h : a ≠ b) : D.height a b (D.x b) = D.y b := by
  have hn := sub_ne_zero.mpr (D.xinj.ne h.symm)
  unfold Drawing.height Drawing.slope
  rw [mul_div_assoc', mul_comm (D.x b - D.x a), mul_div_cancel_right₀ _ hn]
  ring

/-- For a drawing $D$ (`Drawing`) and vertices $a, b$, $s_{ab} = s_{ba}$, where $s_{ab}$ is
`D.slope a b`.

Source: derived here. -/
theorem Drawing.slope_symm (a b : V) : D.slope a b = D.slope b a := by
  unfold Drawing.slope
  rw [← neg_sub (D.y b) (D.y a), ← neg_sub (D.x b) (D.x a), neg_div_neg_eq]

/-- For a drawing $D$ (`Drawing`), vertices $a \ne b$ and every $t \in \mathbb{R}$,
$h_{ab}(t) = h_{ba}(t)$, where $h_{ab}$ is `D.height a b`.

Source: derived here. -/
theorem Drawing.height_symm {a b : V} (h : a ≠ b) (t : ℝ) :
    D.height a b t = D.height b a t := by
  have he := D.height_right h
  unfold Drawing.height at he ⊢
  rw [D.slope_symm a b] at he ⊢
  linear_combination he

/-- For a drawing $D$ (`Drawing`), vertices $a, b$ with $x_a < x_b$ and $t \in \mathbb{R}$ with
$x_a \le t \le x_b$, the point $(t, h_{ab}(t))$ lies on the closed segment from the point of $a$ to
the point of $b$ (`SimpleGraph.Segment`), where $x_v$ is the horizontal coordinate of the point of
$v$ and $h_{ab}$ is `D.height a b`.

Source: derived here. -/
theorem Drawing.height_mem_segment {a b : V} {t : ℝ} (hab : D.x a < D.x b)
    (ht₁ : D.x a ≤ t) (ht₂ : t ≤ D.x b) :
    (t, D.height a b t) ∈ Segment (D.point a) (D.point b) := by
  have hd : 0 < D.x b - D.x a := sub_pos.mpr hab
  refine ⟨(t - D.x a) / (D.x b - D.x a), div_nonneg (sub_nonneg.mpr ht₁) hd.le,
    (div_le_one hd).2 (sub_le_sub_right ht₂ _), ?_, ?_⟩
  · change t = D.x a + (t - D.x a) / (D.x b - D.x a) * (D.x b - D.x a)
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  · change D.height a b t = D.y a + (t - D.x a) / (D.x b - D.x a) * (D.y b - D.y a)
    unfold Drawing.height Drawing.slope
    rw [div_mul_eq_mul_div, mul_div_assoc']

/-- For a drawing $D$ (`Drawing`) and vertices $a, b, c, d$ with $x_a < x_b$, $x_c < x_d$ and
$(a, b) \ne (c, d)$, the sets $\{a, b\}$ and $\{c, d\}$ are different, where $x_v$ is the horizontal
coordinate of the point of $v$.

Source: derived here. -/
theorem Drawing.edges_ne {a b c d : V} (hab : D.x a < D.x b) (hcd : D.x c < D.x d)
    (hne : a ≠ c ∨ b ≠ d) : ({a, b} : Set V) ≠ {c, d} := by
  intro he
  have ha : a = c ∨ a = d := by
    simpa only [he, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (show a ∈ ({a, b} : Set V) from Set.mem_insert a _)
  have hb : b = c ∨ b = d := by
    simpa only [he, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (show b ∈ ({a, b} : Set V) from Set.mem_insert_of_mem _ rfl)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  · exact (lt_asymm hab hcd).elim
  · exact (lt_irrefl _ hab).elim

/-- Let $D$ be a drawing of a simple graph $G$ (`Drawing`), with $p(v)$ the point of the vertex $v$,
let $ab$ and $cd$ be edges of $G$ with $\{a, b\} \ne \{c, d\}$, and let $(t, y) \in \mathbb{R}^2$
lie on the closed segment from $p(a)$ to $p(b)$ and on the closed segment from $p(c)$ to $p(d)$.
Then some vertex $v$ with $v \in \{a, b\}$ and $v \in \{c, d\}$ has $x_v = t$, where $x_v$ is the
horizontal coordinate of $p(v)$.

Source: derived here. -/
theorem Drawing.contact_at_vertex {a b c d : V} {t y : ℝ}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hne : ({a, b} : Set V) ≠ {c, d})
    (h₁ : (t, y) ∈ Segment (D.point a) (D.point b))
    (h₂ : (t, y) ∈ Segment (D.point c) (D.point d)) :
    ∃ v : V, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ D.x v = t := by
  have hp := D.meet hab hcd hne ⟨h₁, h₂⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have get : ∀ {v : V}, (t, y) = D.point v → t = D.x v := fun h ↦ congrArg Prod.fst h
  rcases hp.1 with ha | hb
  · refine ⟨a, Or.inl rfl, hp.2.imp ?_ ?_, (get ha).symm⟩ <;>
      exact fun h ↦ D.xinj ((get ha).symm.trans (get h))
  · refine ⟨b, Or.inr rfl, hp.2.imp ?_ ?_, (get hb).symm⟩ <;>
      exact fun h ↦ D.xinj ((get hb).symm.trans (get h))

/-- Let $D$ be a drawing of a simple graph $G$ (`Drawing`), let $ab$ and $cd$ be edges of $G$ with
$x_a < x_b$, $x_c < x_d$ and $(a, b) \ne (c, d)$, and let $t \in \mathbb{R}$ satisfy
$x_a \le t \le x_b$ and $x_c \le t \le x_d$. If $h_{ab}(t) = h_{cd}(t)$, then some vertex $v$ with
$v \in \{a, b\}$ and $v \in \{c, d\}$ has $x_v = t$. Here $x_v$ is the horizontal coordinate of the
point of $v$ and $h_{ab}$ is `D.height a b`.

Source: derived here. -/
theorem Drawing.height_eq_imp_shared {a b c d : V} {t : ℝ}
    (hab : G.Adj a b) (hcd : G.Adj c d) (habx : D.x a < D.x b) (hcdx : D.x c < D.x d)
    (hne : a ≠ c ∨ b ≠ d) (hta : D.x a ≤ t) (htb : t ≤ D.x b)
    (htc : D.x c ≤ t) (htd : t ≤ D.x d) (ht : D.height a b t = D.height c d t) :
    ∃ v : V, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ D.x v = t :=
  D.contact_at_vertex hab hcd (D.edges_ne habx hcdx hne)
    (D.height_mem_segment habx hta htb) (ht ▸ D.height_mem_segment hcdx htc htd)

/-- Let $A, B \in \mathbb{R}$ and reals $s \le t$ satisfy $A + zB \ne 0$ for every $z$ with
$s \le z \le t$. Then $0 < A + sB$ if and only if $0 < A + tB$.

Source: derived here. -/
theorem affine_sign {A B s t : ℝ} (hst : s ≤ t)
    (hne : ∀ z, s ≤ z → z ≤ t → A + z * B ≠ 0) :
    0 < A + s * B ↔ 0 < A + t * B := by
  by_cases hB : B = 0
  · simp only [hB, mul_zero, add_zero]
  have hz : A + (-A / B) * B = 0 := by rw [div_mul_cancel₀ _ hB, add_neg_cancel]
  have eqn (x : ℝ) : A + x * B = (x - -A / B) * B := by
    rw [sub_mul, div_mul_cancel₀ _ hB]
    ring
  rw [eqn, eqn]
  have sides : -A / B < s ∨ t < -A / B := by
    by_contra! hn
    exact hne _ hn.1 hn.2 hz
  rcases sides with hs | ht
  · have hs' := sub_pos.mpr hs
    have ht' := sub_pos.mpr (hs.trans_le hst)
    simp only [mul_pos_iff, hs', ht', true_and, not_lt_of_gt hs', not_lt_of_gt ht', false_and,
      or_false]
  · have ht' := sub_neg.mpr ht
    have hs' := sub_neg.mpr (hst.trans_lt ht)
    simp only [mul_pos_iff, hs', ht', true_and, not_lt_of_gt hs', not_lt_of_gt ht', false_and,
      false_or]

/-- For a drawing $D$ (`Drawing`), vertices $a, b, c, d$ and reals $s \le t$ such that
$h_{ab}(z) \ne h_{cd}(z)$ for every $z$ with $s \le z \le t$, we have $h_{ab}(s) < h_{cd}(s)$ if and
only if $h_{ab}(t) < h_{cd}(t)$, where $h_{ab}$ is `D.height a b`.

Source: derived here. -/
theorem Drawing.height_lt_iff {a b c d : V} {s t : ℝ} (hst : s ≤ t)
    (hne : ∀ z, s ≤ z → z ≤ t → D.height a b z ≠ D.height c d z) :
    D.height a b s < D.height c d s ↔ D.height a b t < D.height c d t := by
  let A := D.y c - D.x c * D.slope c d - (D.y a - D.x a * D.slope a b)
  let B := D.slope c d - D.slope a b
  have he (z : ℝ) : A + z * B = D.height c d z - D.height a b z := by
    dsimp [A, B, Drawing.height]
    ring
  have hh := affine_sign (A := A) (B := B) hst (by
    intro z hsz hzt
    rw [he]
    exact sub_ne_zero.mpr (Ne.symm (hne z hsz hzt)))
  simpa only [he, sub_pos] using hh

/-- For a drawing $D$ (`Drawing`), vertices $a, b, c$ and $t \in \mathbb{R}$ with $x_a < t$, we have
$h_{ab}(t) < h_{ac}(t)$ if and only if $s_{ab} < s_{ac}$, where $x_a$ is the horizontal coordinate
of the point of $a$, $h_{ab}$ is `D.height a b` and $s_{ab}$ is `D.slope a b`.

Source: derived here. -/
theorem Drawing.height_lt_iff_slope {a b c : V} {t : ℝ} (ht : D.x a < t) :
    D.height a b t < D.height a c t ↔ D.slope a b < D.slope a c := by
  simp only [Drawing.height, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.mpr ht)]

/-- Let $D$ be a drawing of a simple graph $G$ (`Drawing`) and let $ab$ and $ac$ be edges of $G$
with $x_a < x_b$, $x_a < x_c$ and $b \ne c$. Then $s_{ab} \ne s_{ac}$, where $x_v$ is the horizontal
coordinate of the point of $v$ and $s_{ab}$ is `D.slope a b`.

Source: derived here. -/
theorem Drawing.slope_ne {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hb : D.x a < D.x b) (hc : D.x a < D.x c) (hne : b ≠ c) :
    D.slope a b ≠ D.slope a c := by
  intro he
  let t := (D.x a + min (D.x b) (D.x c)) / 2
  have hmin := lt_min hb hc
  have ht : D.x a < t := by dsimp [t]; linarith
  have htm : t < min (D.x b) (D.x c) := by dsimp [t]; linarith
  have htb := htm.trans_le (min_le_left (D.x b) (D.x c))
  have htc := htm.trans_le (min_le_right (D.x b) (D.x c))
  have hhh : D.height a b t = D.height a c t := by simp only [Drawing.height, he]
  obtain ⟨w, hw, _, hxt⟩ := D.height_eq_imp_shared hab hac hb hc (Or.inr hne)
    ht.le htb.le ht.le htc.le hhh
  rcases hw with rfl | rfl
  · exact ht.ne hxt
  · exact htb.ne hxt.symm

end Lines

end

/-! ### The signed ray count -/

section

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- For a drawing $D$ (`Drawing`), vertices $a, b$ and $x \in \mathbb{R}$, `Span D a b x` states
$\min(x_a, x_b) \le x \le \max(x_a, x_b)$, where $x_v$ is the horizontal coordinate of the point of
$v$.

Source: derived here. -/
def Span (a b : V) (x : ℝ) : Prop := min (D.x a) (D.x b) ≤ x ∧ x ≤ max (D.x a) (D.x b)

/-- For a drawing $D$ (`Drawing`), vertices $a, b$ and $x \in \mathbb{R}$, the condition
$\min(x_a, x_b) \le x \le \max(x_a, x_b)$ of `Span D a b x` holds if and only if the same condition
`Span D b a x` with $a$ and $b$ exchanged holds, where $x_v$ is the horizontal coordinate of the
point of $v$.

Source: derived here. -/
theorem span_comm (a b : V) (x : ℝ) : Span D a b x ↔ Span D b a x := by
  simp only [Span, min_comm, max_comm]

/-- The closed segment is independent of its orientation. -/
private theorem segment_swap (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  have go (a b : ℝ × ℝ) : Segment a b ⊆ Segment b a := by
    intro p hp
    rcases hp with ⟨t, ht₀, ht₁, hx, hy⟩
    refine ⟨1 - t, sub_nonneg.mpr ht₁, sub_le_self _ ht₀, ?_, ?_⟩
    · rw [hx]
      ring
    · rw [hy]
      ring
  exact Set.Subset.antisymm (go a b) (go b a)

private theorem height_mem {a b : V} {t : ℝ} (h : a ≠ b) (ht : Span D a b t) :
    (t, D.height a b t) ∈ Segment (D.point a) (D.point b) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with hl | hr
  · simp only [Span, min_eq_left hl.le, max_eq_right hl.le] at ht
    exact D.height_mem_segment hl ht.1 ht.2
  · simp only [Span, min_eq_right hr.le, max_eq_left hr.le] at ht
    rw [D.height_symm h, segment_swap]
    exact D.height_mem_segment hr ht.1 ht.2

/-- Let $D$ be a drawing of a simple graph $G$ (`Drawing`), let $ab$ and $cd$ be edges of $G$ with
$\{a, b\} \ne \{c, d\}$, and let $t \in \mathbb{R}$ lie between $x_a$ and $x_b$ and between $x_c$
and $x_d$ (`Span`). If $h_{ab}(t) = h_{cd}(t)$, then some vertex $w \in \{a, b\} \cap \{c, d\}$ has
$x_w = t$. Here $x_v$ is the horizontal coordinate of the point of $v$ and $h_{ab}$ is
`D.height a b`.

Source: derived here. -/
theorem shared_of_equal {a b c d : V} {t : ℝ} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hd : ({a, b} : Set V) ≠ {c, d}) (h₁ : Span D a b t) (h₂ : Span D c d t)
    (he : D.height a b t = D.height c d t) :
    ∃ w : V, w ∈ ({a, b} : Set V) ∧ w ∈ ({c, d} : Set V) ∧ D.x w = t := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    D.contact_at_vertex hab hcd hd (height_mem D hab.ne h₁) (he ▸ height_mem D hcd.ne h₂)

/-- For a proposition $P$, `tick P` is the integer $[P]$, equal to $1$ if $P$ holds and to $0$
otherwise.

Source: derived here. -/
noncomputable def tick (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

private theorem tick_sub {x s t : ℝ} (hst : s ≤ t) :
    tick (x ≤ t) - tick (x ≤ s) = tick (s < x ∧ x ≤ t) := by
  by_cases hs : x ≤ s
  · have ht := hs.trans hst
    simp [tick, hs, ht, not_lt_of_ge hs]
  · by_cases ht : x ≤ t <;> simp [tick, hs, ht, lt_of_not_ge hs]

/-- For a drawing $D$ (`Drawing`), vertices $a, b$ and $t, y \in \mathbb{R}$, `rayEdge D a b t y` is
the integer $r_{ab}(t, y) = [y < h_{ab}(t)] \cdot ([x_a \le t] - [x_b \le t])$, where $[P]$ is $1$
if $P$ holds and $0$ otherwise (`tick`), $x_v$ is the horizontal coordinate of the point of $v$ and
$h_{ab}$ is `D.height a b`.

Source: derived here. -/
noncomputable def rayEdge (a b : V) (t y : ℝ) : ℤ :=
  tick (y < D.height a b t) * (tick (D.x a ≤ t) - tick (D.x b ≤ t))

/-- For a drawing $D$ (`Drawing`), vertices $a \ne b$ and $t, y \in \mathbb{R}$,
$r_{ba}(t, y) = -r_{ab}(t, y)$, where $r_{ab}(t, y)$ is `rayEdge D a b t y`.

Source: derived here. -/
theorem rayEdge_rev {a b : V} (hn : a ≠ b) (t y : ℝ) :
    rayEdge D b a t y = -rayEdge D a b t y := by
  unfold rayEdge
  rw [D.height_symm hn]
  ring

/-- For a drawing $D$ (`Drawing`), vertices $p, q, a$ and $s, t \in \mathbb{R}$, `cut D p q s t a`
is the integer $[s < x_a \le t \text{ and } h_{pq}(x_a) < y_a]$, equal to $1$ if the condition holds
and to $0$ otherwise, where $x_a$ and $y_a$ are the coordinates of the point of $a$ and $h_{pq}$ is
`D.height p q`.

Source: derived here. -/
noncomputable def cut (p q : V) (s t : ℝ) (a : V) : ℤ :=
  tick (s < D.x a ∧ D.x a ≤ t ∧ D.height p q (D.x a) < D.y a)

private theorem edge_diff_forward {a b p q : V} {s t : ℝ} (hab : D.x a < D.x b)
    (hst : s ≤ t) (hsep : ∀ z, s ≤ z → z ≤ t → Span D a b z →
      D.height p q z ≠ D.height a b z) :
    rayEdge D a b t (D.height p q t) - rayEdge D a b s (D.height p q s) =
      cut D p q s t a - cut D p q s t b := by
  let F := ∃ z, s ≤ z ∧ z ≤ t ∧ Span D a b z ∧ D.height p q z < D.height a b z
  have stable (u : ℝ) (hsu : s ≤ u) (hut : u ≤ t) (hu : Span D a b u) :
      (D.height p q u < D.height a b u) ↔ F := by
    refine ⟨fun h ↦ ⟨u, hsu, hut, hu, h⟩, ?_⟩
    rintro ⟨z, hsz, hzt, hz, hl⟩
    rcases le_total z u with hzu | huz
    · apply (D.height_lt_iff hzu ?_).mp hl
      intro w hzw hwu
      exact hsep _ (hsz.trans hzw) (hwu.trans hut) ⟨hz.1.trans hzw, hwu.trans hu.2⟩
    · apply (D.height_lt_iff huz ?_).mpr hl
      intro w huw hwz
      exact hsep _ (hsu.trans huw) (hwz.trans hzt) ⟨hu.1.trans huw, hwz.trans hz.2⟩
  have ray (u : ℝ) (hs : s ≤ u) (ht : u ≤ t) :
      rayEdge D a b u (D.height p q u) =
        tick F * (tick (D.x a ≤ u) - tick (D.x b ≤ u)) := by
    by_cases ha : D.x a ≤ u
    · by_cases hb : D.x b ≤ u
      · simp [rayEdge, tick, ha, hb]
      · have hu : Span D a b u := by
          simpa only [Span, min_eq_left hab.le, max_eq_right hab.le]
            using And.intro ha (lt_of_not_ge hb).le
        rw [rayEdge, stable _ hs ht hu]
    · have hb : ¬ D.x b ≤ u := fun hb ↦ ha (hab.le.trans hb)
      simp [rayEdge, tick, ha, hb]
  have cut_eq (w : V) (hw : Span D a b (D.x w)) (he : D.height a b (D.x w) = D.y w) :
      cut D p q s t w = tick F * (tick (D.x w ≤ t) - tick (D.x w ≤ s)) := by
    rw [cut, tick_sub hst]
    by_cases hs : s < D.x w ∧ D.x w ≤ t
    · rw [← he, stable _ hs.1.le hs.2 hw]
      have hF : (s < D.x w ∧ D.x w ≤ t ∧ F) = F := propext
        ⟨fun h ↦ h.2.2, fun h ↦ ⟨hs.1, hs.2, h⟩⟩
      rw [hF]
      have hOne : tick (s < D.x w ∧ D.x w ≤ t) = 1 := by simp only [tick, ite_eq_left hs]
      rw [hOne, mul_one]
    · have h : ¬(s < D.x w ∧ D.x w ≤ t ∧ D.height p q (D.x w) < D.y w) :=
        fun hc ↦ hs ⟨hc.1, hc.2.1⟩
      simp only [tick, h, hs, ite_false, mul_zero]
  have ha : Span D a b (D.x a) := by
    simpa only [Span, min_eq_left hab.le, max_eq_right hab.le] using And.intro le_rfl hab.le
  have hb : Span D a b (D.x b) := by
    simpa only [Span, min_eq_left hab.le, max_eq_right hab.le] using And.intro hab.le le_rfl
  rw [ray _ hst le_rfl, ray _ le_rfl hst, cut_eq a ha (D.height_left a b),
    cut_eq b hb (D.height_right (ne_of_apply_ne D.x hab.ne))]
  ring

/-- Let $D$ be a drawing (`Drawing`), let $a \ne b$, $p$ and $q$ be vertices, and let $s \le t$ be
reals such that $h_{pq}(z) \ne h_{ab}(z)$ for every $z$ with $s \le z \le t$ that lies between $x_a$
and $x_b$ (`Span`). Then
$$r_{ab}(t, h_{pq}(t)) - r_{ab}(s, h_{pq}(s)) = c(a) - c(b),$$
where $x_v$ is the horizontal coordinate of the point of $v$, $h_{ab}$ is `D.height a b`,
$r_{ab}(t, y)$ is `rayEdge D a b t y` and $c(v)$ is `cut D p q s t v`.

Source: derived here. -/
theorem edge_diff {a b p q : V} {s t : ℝ} (hn : a ≠ b) (hst : s ≤ t)
    (hsep : ∀ z, s ≤ z → z ≤ t → Span D a b z → D.height p q z ≠ D.height a b z) :
    rayEdge D a b t (D.height p q t) - rayEdge D a b s (D.height p q s) =
      cut D p q s t a - cut D p q s t b := by
  rcases lt_or_gt_of_ne (D.xinj.ne hn) with h | h
  · exact edge_diff_forward D h hst hsep
  · have he := edge_diff_forward D (p := p) (q := q) h hst (by
      intro z hs ht hz
      rw [← D.height_symm hn]
      exact hsep _ hs ht ((span_comm D _ _ _).2 hz))
    rw [rayEdge_rev D hn, rayEdge_rev D hn] at he
    omega

end

end FiveColor

end MetaMathlibExt
