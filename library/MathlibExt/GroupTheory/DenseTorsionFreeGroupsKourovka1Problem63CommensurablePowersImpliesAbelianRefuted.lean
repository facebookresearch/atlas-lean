/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Defs
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Algebra.BigOperators.Finprod
import MathlibExt.GroupTheory.ProjectionComplex.Reconstruction

/-!
# Noncommuting elements with common powers in a torsion-free group

In some non-abelian torsion-free group, every pair of nonidentity elements has a common power
with both integer exponents nonzero.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63 (P. G.
Kontorovich) (not read; unverified).
UnsolvedMath record UM-00700054 (`KOU-1.63`), dataset ulamai/UnsolvedMath v1.8.0, CC
BY 4.0.
-/

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

@[expose] public section

/-- Kourovka 1.63(b) (P. G. Kontorovich): a torsion-free group in which any two nontrivial elements
`x`, `y` satisfy `x ^ k = y ^ l` for some nonzero integers `k`, `l` is abelian. -/
def commensurablePowersImpliesAbelian : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsionFree G →
    (∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ k l : ℤ, k ≠ 0 ∧ l ≠ 0 ∧ x ^ k = y ^ l) →
      ∀ a b : G, a * b = b * a

end

namespace Periods

abbrev F := FreeGroup Bool
abbrev C := Multiplicative ℤ
abbrev W := F × C
abbrev Table := Set (F × ℕ)

def z : W := (1, Multiplicative.ofAdd 1)
def u (a : F) : W := (a, 1)

def rels (R : Table) : Set W := {x | ∃ a n, (a, n) ∈ R ∧ x = u a ^ n / z}
def K (R : Table) := Subgroup.normalClosure (rels R)
instance instNormalK (R : Table) : (K R).Normal := by unfold K; infer_instance
abbrev E (R : Table) := W ⧸ K R
def q (R : Table) : W →* E R := QuotientGroup.mk' (K R)

def Handles (R : Table) (w : F) : Prop :=
  ∃ a n, (a, n) ∈ R ∧ ∃ j : ℤ, w / a ^ j ∈
    Subgroup.normalClosure {v : F | ∃ b m, (b, m) ∈ R ∧ v = b ^ m}

def Covers (R : Table) : Prop := ∀ w, Handles R w

def Valid (R : Table) : Prop := ∀ a n, (a, n) ∈ R → 3 ∣ n ∧ 0 < n

theorem Handles.mono {R T : Table} {w : F} (h : Handles R w) (sub : R ⊆ T) : Handles T w := by
  obtain ⟨a, n, ha, j, hj⟩ := h
  refine ⟨a, n, sub ha, j, Subgroup.normalClosure_mono ?_ hj⟩
  rintro _ ⟨b, m, hb, rfl⟩
  exact ⟨b, m, sub hb, rfl⟩

def Balanced (R : Table) : Prop := ∀ k : ℤ, z ^ k ∈ K R → k = 0

structure Good (R : Table) : Prop where
  exps : ∀ a n, (a, n) ∈ R → 3 ∣ n ∧ 0 < n
  letters : ∃ n, (FreeGroup.of true, n) ∈ R ∧ (FreeGroup.of false, n) ∈ R
  covers : Covers R
  balanced : Balanced R

theorem mem_iff {R : Table} (x : W) : q R x = 1 ↔ x ∈ K R :=
  QuotientGroup.eq_one_iff x

/-- Local certificate for adding a family of relators. The edges include left
multiplication by all conjugates. A strict peak may be replaced by at most two
edges of strictly smaller height. -/
structure Peak {G : Type} [Group G] (c : G) (S : Set G) where
  edge : G → G → Prop
  ht : G → ℕ
  zero : ∀ k : ℤ, ht (c ^ k) = 0
  adjacent : ∀ s ∈ S, ∀ g x : G, edge x (g * s * g⁻¹ * x)
  symm : ∀ {x y}, edge x y → edge y x
  strict : ∀ {x y}, edge x y → ht x ≠ ht y
  peak : ∀ {x y z}, edge x y → edge x z → ht y < ht x → ht z < ht x →
    y = z ∨ ∃ t, edge y t ∧ edge t z ∧ ht t < ht x

namespace Peak
variable {G : Type} [Group G] {c : G} {S : Set G} (d : Peak c S)

inductive Down : G → Prop where
  | root : Down 1
  | cons {x y : G} : d.edge x y → d.ht y < d.ht x → Down y → Down x

theorem root_zero : d.ht 1 = 0 := by simpa using d.zero 0

theorem low {x : G} (h : d.Down x) (hz : d.ht x = 0) : x = 1 := by
  cases h with
  | root => rfl
  | cons _ hlt _ => omega

theorem edge_down (n : ℕ) : ∀ {x y : G}, d.ht x < n → d.ht y < n →
    d.edge x y → d.Down x → d.Down y := by
  induction n with
  | zero => intro x y hx; omega
  | succ n ih =>
    intro x y hx hy hxy h
    rcases lt_or_gt_of_ne (d.strict hxy) with hlt | hlt
    · exact Down.cons (d.symm hxy) hlt h
    cases h with
    | root => rw [d.root_zero] at hlt; omega
    | @cons _ z hxz hz hd =>
      rcases d.peak hxz hxy hz hlt with rfl | ⟨t, hzt, hty, ht⟩
      · exact hd
      · exact ih (by omega) (by omega) hty (ih (by omega) (by omega) hzt hd)

theorem down_of_mem {w : G} (hk : w ∈ Subgroup.normalClosure S) : d.Down w := by
  have aux : ∀ w ∈ Subgroup.normalClosure S, ∀ x, d.Down x ↔ d.Down (w * x) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hw
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      intro x
      have h := d.adjacent a ha g x
      exact ⟨d.edge_down (d.ht x + d.ht (g * a * g⁻¹ * x) + 1) (by omega) (by omega) h,
        d.edge_down (d.ht x + d.ht (g * a * g⁻¹ * x) + 1) (by omega) (by omega) (d.symm h)⟩
    | one => simp
    | mul a b _ _ ia ib => intro x; rw [mul_assoc]; exact (ib x).trans (ia _)
    | inv a _ ia => intro x; simpa using (ia (a⁻¹ * x)).symm
  simpa using (aux _ hk 1).mp Down.root

include d in
theorem no_collapse {k : ℤ} (hk : c ^ k ∈ Subgroup.normalClosure S) : c ^ k = 1 :=
  d.low (d.down_of_mem hk) (d.zero k)

end Peak

/-- A step only mentions the *old* quotient. -/
def Step (R T : Table) : Prop :=
  R ⊆ T ∧ Nonempty (Peak (q R z) (q R '' (rels T \ rels R)))

theorem step_balanced {R T : Table} (b : Balanced R) (h : Step R T) : Balanced T := by
  obtain ⟨_, ⟨d⟩⟩ := h
  have sub : K T ≤ (Subgroup.normalClosure (q R '' (rels T \ rels R))).comap (q R) := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    change q R x ∈ Subgroup.normalClosure _
    by_cases ho : x ∈ rels R
    · rw [(mem_iff x).mpr (Subgroup.subset_normalClosure ho)]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_normalClosure ⟨x, ⟨hx, ho⟩, rfl⟩
  intro k hk
  have hm : q R (z ^ k) ∈ Subgroup.normalClosure _ := sub hk
  rw [map_zpow] at hm
  apply b
  rw [← mem_iff, map_zpow]
  exact d.no_collapse hm

theorem K_mono {R T : Table} (h : R ⊆ T) : K R ≤ K T := by
  apply Subgroup.normalClosure_mono
  rintro _ ⟨a, n, ha, rfl⟩
  exact ⟨a, n, h ha, rfl⟩

theorem balanced_union (A : ℕ → Table) (hm : Monotone A) (hb : ∀ i, Balanced (A i)) :
    Balanced (⋃ i, A i) := by
  have hd : Directed (· ≤ ·) (fun i => K (A i)) :=
    Monotone.directed_le fun _ _ hij => K_mono (hm hij)
  have sub : K (⋃ i, A i) ≤ ⨆ i, K (A i) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, n, ha, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact (le_iSup (fun j => K (A j)) i : K (A i) ≤ _) (Subgroup.subset_normalClosure
      (s := rels (A i)) ⟨a, n, hi, rfl⟩)
  intro k hk
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp (sub hk)
  exact hb i k hi

def seed : Table := {p | p.2 = 3 ∧ ∃ b : Bool, IsConj (FreeGroup.of b) p.1}

theorem seed_valid : Valid seed := by
  intro a n h
  rw [show n = 3 from h.1]
  decide

theorem seed_balanced : Balanced seed := by
  let f : F →* C := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  let g : W →* C := (f.comp (MonoidHom.fst F C)) * (MonoidHom.snd F C) ^ 3
  have sub : K seed ≤ g.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, n, ha, rfl⟩
    have hn : n = 3 := ha.1
    obtain ⟨b, hb⟩ := ha.2
    have he : f a = Multiplicative.ofAdd 1 := by
      change IsConj (FreeGroup.of b) a at hb
      obtain ⟨d, hd⟩ := isConj_iff.mp hb
      rw [← hd, map_mul, map_mul, map_inv, mul_comm (f d), mul_inv_cancel_right]
      simp [f]
    change g (u a ^ n / z) = 1
    rw [map_div, map_pow, hn]
    simp [g, u, z, he]
  intro k hk
  have hz := MonoidHom.mem_ker.mp (sub hk)
  have ht := congrArg Multiplicative.toAdd hz
  simp [g, z] at ht
  omega

theorem of_extension (P : Table → Prop) (base : P seed)
    (next : ∀ R, P R → Valid R → Balanced R → ∀ w, ∃ T, P T ∧ Valid T ∧ Step R T ∧ Handles T w) :
    ∃ R : Table, Good R := by
  obtain ⟨f, hf⟩ := exists_surjective_nat F
  let St := {R : Table // P R ∧ Valid R ∧ Balanced R}
  have hn : ∀ (r : St) (i : ℕ), ∃ t : St, r.val ⊆ t.val ∧ Handles t.val (f i) := by
    intro r i
    obtain ⟨T, hp, hv, hs, hw⟩ := next _ r.2.1 r.2.2.1 r.2.2.2 (f i)
    exact ⟨⟨T, hp, hv, step_balanced r.2.2.2 hs⟩, hs.1, hw⟩
  choose add had using hn
  let stages : ℕ → St := Nat.rec (motive := fun _ => St) ⟨seed, base, seed_valid, seed_balanced⟩
    (fun i r => add r i)
  let A (i : ℕ) := (stages i).val
  have hm : Monotone A := monotone_nat_of_le_succ fun i => (had (stages i) i).1
  have init (b : Bool) : (FreeGroup.of b, 3) ∈ ⋃ i, A i :=
    Set.mem_iUnion.mpr ⟨0, show (FreeGroup.of b, 3) ∈ seed from ⟨rfl, b, IsConj.refl _⟩⟩
  refine ⟨⋃ i, A i, ?_, ⟨3, init true, init false⟩, ?_, balanced_union A hm (fun i =>
    (stages i).2.2.2)⟩
  · intro a n h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact (stages i).2.2.1 a n hi
  · intro w
    obtain ⟨i, rfl⟩ := hf w
    have hw : Handles (A (i+1)) (f i) := (had (stages i) i).2
    exact hw.mono (Set.subset_iUnion A (i+1))

section Lifting

variable {G B : Type} [Group G] [Group B]

def slide (r g : G) (e : Bool) := g * (if e then r else r⁻¹) * g⁻¹

@[simp] theorem slide_map (p : G →* B) (r g : G) (e : Bool) :
    p (slide r g e) = slide (p r) (p g) e := by cases e <;> simp [slide]

theorem slide_inv (r g : G) (e : Bool) : slide r g (!e) = (slide r g e)⁻¹ := by
  cases e <;> simp [slide, mul_assoc]

theorem slide_conj (r a g : G) (e : Bool) :
    slide r (a * g) e = a * slide r g e * a⁻¹ := by simp [slide, mul_assoc]

/-- This test takes place entirely in the ordinary group, before imposing `b ^ n = 1`.
A peak at two different axes has one of its two opposite corners lower. -/
structure Height (b : B) (n : ℕ) where
  d : B → ℕ
  origin : d 1 = 0
  moves : ∀ g e x, d x ≠ d (slide (b ^ n) g e * x)
  fork : ∀ g h e f x,
    d (slide (b ^ n) g e * x) < d x → d (slide (b ^ n) h f * x) < d x →
    (e = f ∧ ∃ k : ℤ, g = h * b ^ k) ∨
    d (slide (b ^ n) g e * (slide (b ^ n) h f * x)) < d x ∨
    d (slide (b ^ n) h f * (slide (b ^ n) g e * x)) < d x

/-- An integral coordinate on each translate of `⟨b⟩`. The distance splits
exactly across long projections; the two upper bounds apply even after folding
an endpoint all the way back to the projection of the other one. -/
structure Axes (b : B) where
  c : ℤ
  hc : 1 ≤ c
  len : B → ℕ
  zero : len 1 = 0
  p : B → B → ℤ
  side : B → B → ℤ
  foot : B → B → ℤ
  bridge : B → B → ℤ
  same : ∀ g h, (∃ k : ℤ, g = h * b ^ k) → ∀ x, p g x - p g 1 = p h x - p h 1
  shift : ∀ g x (k : ℤ), p g (g * b ^ k * g⁻¹ * x) = p g x + k
  fixed : ∀ g x (k : ℤ), side g (g * b ^ k * g⁻¹ * x) = side g x
  shadow : ∀ g h, (¬ ∃ k : ℤ, g = h * b ^ k) → ∀ x,
    c < |p g x - foot g h| → p h x = foot h g
  one_le : ∀ g x y,
    (len (x⁻¹ * y) : ℤ) ≤ side g x + side g y + |p g y - p g x| + 4*c
  one_eq : ∀ g x y, c < |p g y - p g x| →
    (len (x⁻¹ * y) : ℤ) = side g x + side g y + |p g y - p g x| - c
  two_le : ∀ g h, (¬ ∃ k : ℤ, g = h * b ^ k) → ∀ x y,
    (len (x⁻¹ * y) : ℤ) ≤ side g x + bridge g h + side h y +
      |foot g h - p g x| + |p h y - foot h g| + 8*c
  two_eq : ∀ g h, (¬ ∃ k : ℤ, g = h * b ^ k) → ∀ x y,
    c < |foot g h - p g x| → c < |p h y - foot h g| →
    (len (x⁻¹ * y) : ℤ) = side g x + bridge g h + side h y +
      |foot g h - p g x| + |p h y - foot h g| - 2*c

namespace Axes
variable {b : B} (A : Axes b)

def jump (n : ℕ) (e : Bool) : ℤ := if e then n else -(n : ℤ)

theorem slide_eq (g : B) (n : ℕ) (e : Bool) :
    slide (b ^ n) g e = g * b ^ jump n e * g⁻¹ := by cases e <;> simp [slide, jump]

theorem different {g h : B} (ne : ¬ ∃ k : ℤ, g = h * b ^ k) : ¬ ∃ k : ℤ, h = g * b ^ k := by
  rintro ⟨k, rfl⟩
  exact ne ⟨-k, by simp [mul_assoc]⟩

theorem decrease (g x : B) (k : ℤ) (hk : 30 * A.c < |k|)
    (ha : |A.p g x - A.p g 1 + k| < |A.p g x - A.p g 1|) :
    A.len (g * b ^ k * g⁻¹ * x) < A.len x := by
  have hc := A.hc
  have hbig : A.c < |A.p g x - A.p g 1| := by
    simp only [Int.abs_eq_natAbs] at *; omega
  have old := A.one_eq g 1 x hbig
  simp only [inv_one, one_mul] at old
  have hp : A.p g (g * b ^ k * g⁻¹ * x) - A.p g 1 = A.p g x - A.p g 1 + k := by
    rw [A.shift]; omega
  by_cases hn : A.c < |A.p g x - A.p g 1 + k|
  · have he := A.one_eq g 1 (g * b ^ k * g⁻¹ * x) (by rw [hp]; exact hn)
    rw [inv_one, one_mul, A.fixed, hp] at he
    omega
  · have he := A.one_le g 1 (g * b ^ k * g⁻¹ * x)
    rw [inv_one, one_mul, A.fixed, hp] at he
    simp only [Int.abs_eq_natAbs] at *; omega

theorem compare (g x : B) (n : ℕ) (e : Bool) (hn : 30 * A.c < n) (odd : Odd n) :
    A.len (slide (b ^ n) g e * x) < A.len x ∧
        |A.p g x - A.p g 1 + jump n e| < |A.p g x - A.p g 1| ∨
    A.len x < A.len (slide (b ^ n) g e * x) := by
  have hj : |jump n e| = (n : ℤ) := by cases e <;> simp [jump]
  rw [slide_eq]
  by_cases hw : |A.p g x - A.p g 1 + jump n e| < |A.p g x - A.p g 1|
  · exact Or.inl ⟨A.decrease g x _ (hj ▸ hn) hw, hw⟩
  right
  have hrev := A.decrease g (g * b ^ jump n e * g⁻¹ * x) (-jump n e)
    (by rw [abs_neg, hj]; exact hn) (by
      rw [A.shift]
      obtain ⟨m, hm⟩ := odd
      cases e <;>
        simp only [Int.abs_eq_natAbs, jump, Bool.false_eq_true, ite_false, ite_true] at * <;> omega)
  rw [zpow_neg, ← show (g * b ^ jump n e * g⁻¹)⁻¹ = g * (b ^ jump n e)⁻¹ * g⁻¹ by
    simp [mul_assoc], inv_mul_cancel_left] at hrev
  exact hrev

theorem double_drop (g h x : B) (i j : ℤ) (ne : ¬ ∃ k : ℤ, g = h * b ^ k)
    (hi : 30 * A.c < |i|) (hj : 30 * A.c < |j|)
    (h1 : |A.p g x - A.p g 1 + i| < |A.p g x - A.p g 1|)
    (h2 : |A.p h x - A.p h 1 + j| < |A.p h x - A.p h 1|)
    (hg : A.p g x = A.foot g h) (hh : A.p h 1 = A.foot h g) :
    A.len (g * b ^ i * g⁻¹ * (h * b ^ j * h⁻¹ * x)) < A.len x := by
  have hc := A.hc
  rw [hg] at h1
  rw [hh] at h2
  have h3 : 12 * A.c < |A.foot g h - A.p g 1| := by
    simp only [Int.abs_eq_natAbs] at h1 hi ⊢; omega
  have h4 : 12 * A.c < |A.p h x - A.foot h g| := by
    simp only [Int.abs_eq_natAbs] at h2 hj ⊢; omega
  have old := A.two_eq g h ne 1 x (by omega) (by omega)
  rw [inv_one, one_mul] at old
  let l := g * b ^ (-i) * g⁻¹ * 1
  let r := h * b ^ j * h⁻¹ * x
  have len : l⁻¹ * r = g * b ^ i * g⁻¹ * (h * b ^ j * h⁻¹ * x) := by
    simp [l, r, mul_assoc]
  have eq1 : A.foot g h - A.p g l = A.foot g h - A.p g 1 + i := by
    unfold l; rw [A.shift]; omega
  have eq2 : A.p h r - A.foot h g = A.p h x - A.foot h g + j := by
    unfold r; rw [A.shift]; omega
  have se1 : A.side g l = A.side g 1 := A.fixed _ _ _
  have se2 : A.side h r = A.side h x := A.fixed _ _ _
  by_cases hh' : A.c < |A.foot g h - A.p g l| ∧ A.c < |A.p h r - A.foot h g|
  · have he := A.two_eq g h ne l r hh'.1 hh'.2
    rw [len, se1, se2, eq1, eq2] at he
    omega
  · have he := A.two_le g h ne l r
    rw [len, se1, se2, eq1, eq2] at he
    rw [eq1, eq2] at hh'
    omega

theorem ordered (g h x : B) (ne : ¬ ∃ k : ℤ, g = h * b ^ k)
    (h1 : 2 * A.c < |A.p g x - A.p g 1|) (h2 : 2 * A.c < |A.p h x - A.p h 1|) :
    (A.p g x = A.foot g h ∧ A.p h 1 = A.foot h g) ∨
    (A.p h x = A.foot h g ∧ A.p g 1 = A.foot g h) := by
  by_cases hl : A.c < |A.p g 1 - A.foot g h|
  · have e := A.shadow g h ne 1 hl
    exact Or.inl ⟨A.shadow h g (different ne) x (by rw [← e]; have := A.hc; omega), e⟩
  · have e := A.shadow g h ne x (by simp only [Int.abs_eq_natAbs] at hl h1 ⊢; omega)
    exact Or.inr ⟨e, A.shadow h g (different ne) 1 (by rw [← e, abs_sub_comm]; have := A.hc; omega)⟩

def height (n : ℕ) (hn : 30 * A.c < n) (odd : Odd n) : Height b n where
  d := A.len
  origin := A.zero
  moves := by
    intro g e x
    rcases A.compare g x n e hn odd with h | h
    · exact h.1.ne'
    · exact h.ne
  fork := by
    intro g h e f x h1 h2
    have h3 := ((A.compare g x n e hn odd).resolve_right h1.not_gt).2
    have h4 := ((A.compare h x n f hn odd).resolve_right h2.not_gt).2
    have hc := A.hc
    by_cases he : ∃ k : ℤ, g = h * b ^ k
    · left
      refine ⟨?_, he⟩
      rw [A.same g h he x] at h3
      cases e <;> cases f <;> try rfl
      all_goals
        simp [jump] at h3 h4
        simp only [Int.abs_eq_natAbs] at h3 h4
        omega
    right
    have hi : 30 * A.c < |jump n e| := by cases e <;> simpa [jump] using hn
    have hj : 30 * A.c < |jump n f| := by cases f <;> simpa [jump] using hn
    have h5 : 2 * A.c < |A.p g x - A.p g 1| := by
      simp only [Int.abs_eq_natAbs] at hi h3 ⊢; omega
    have h6 : 2 * A.c < |A.p h x - A.p h 1| := by
      simp only [Int.abs_eq_natAbs] at hj h4 ⊢; omega
    simp only [slide_eq]
    rcases A.ordered g h x he h5 h6 with h7 | h7
    · exact Or.inl (A.double_drop g h x _ _ he hi hj h3 h4 h7.1 h7.2)
    · exact Or.inr (A.double_drop h g x _ _ (different he) hj hi h4 h3 h7.1 h7.2)

end Axes

noncomputable section

/-- Coordinates for a family of axes. The coordinate on `i` is defined both
on ordinary points and on other axes; the coordinate of `i` itself is unused. -/
structure Projection (I X : Type) where
  v : I → X
  inj : Function.Injective v
  p : I → X → ℤ
  m : ℤ
  pos : 0 < m
  shadow : ∀ i j, i ≠ j → ∀ x, x ≠ v i → m < |p i x - p i (v j)| → p j x = p j (v i)
  finite : ∀ x y, Set.Finite {i | x ≠ v i ∧ y ≠ v i ∧ 4 * m < |p i y - p i x|}

namespace Projection
variable {I X : Type} (D : Projection I X)

open Classical in
def cost (x y : X) (i : I) : ℤ :=
  if x = D.v i ∨ y = D.v i then 0 else max (|D.p i y - D.p i x| - 4 * D.m) 0

def dist (x y : X) := ∑ᶠ i, D.cost x y i

theorem cost_nn (x y : X) (i : I) : 0 ≤ D.cost x y i := by unfold cost; split <;> omega

theorem cost_swap (x y : X) (i : I) : D.cost x y i = D.cost y x i := by
  classical
  simp only [cost, or_comm, abs_sub_comm]

theorem supp (x y : X) : (Function.support (D.cost x y)).Finite := by
  apply (D.finite x y).subset
  intro i hi
  change D.cost x y i ≠ 0 at hi
  unfold cost at hi
  split at hi
  · contradiction
  · exact ⟨by tauto, by tauto, by omega⟩

theorem finite_sum (x y : X) (s : Finset I) (h : Function.support (D.cost x y) ⊆ ↑s) :
    ∑ i ∈ s, D.cost x y i = D.dist x y := by
  exact (finsum_eq_finsetSum_of_support_subset _ h).symm

theorem sum_le (x y : X) (s : Finset I) : ∑ i ∈ s, D.cost x y i ≤ D.dist x y := by
  classical
  let t := s ∪ (D.supp x y).toFinset
  rw [← D.finite_sum x y t (by simp [t])]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun i _ _ => D.cost_nn x y i)

theorem nn (x y : X) : 0 ≤ D.dist x y := by simpa using D.sum_le x y ∅

theorem swap (x y : X) : D.dist x y = D.dist y x := by
  unfold dist; simp_rw [D.cost_swap x y]

theorem segment (x y : X) (i k : I) (h : k ≠ i) (hx : x ≠ D.v i) (hy : y ≠ D.v i)
    (large : 4 * D.m < |D.p i y - D.p i x|) :
    D.cost x y k = D.cost x (D.v i) k + D.cost (D.v i) y k := by
  classical
  have hv := D.inj.ne h.symm
  by_cases he : D.m < |D.p i x - D.p i (D.v k)|
  · have hp := D.shadow i k h.symm x hx he
    have hn : x ≠ D.v k := by rintro rfl; have := D.pos; simp at he; omega
    simp [cost, hn, hv, hp, D.pos.le]
  · have ht : D.m < |D.p i y - D.p i (D.v k)| := by
      simp only [Int.abs_eq_natAbs] at large he ⊢; omega
    have hp := D.shadow i k h.symm y hy ht
    have hn : y ≠ D.v k := by rintro rfl; have := D.pos; simp at ht; omega
    simp [cost, hn, hv, hp, D.pos.le]

theorem exact_split (x y : X) (i : I) (hx : x ≠ D.v i) (hy : y ≠ D.v i)
    (large : 4 * D.m < |D.p i y - D.p i x|) :
    D.dist x y = D.dist x (D.v i) + D.dist (D.v i) y + |D.p i y - D.p i x| - 4 * D.m := by
  classical
  let s := insert i ((D.supp x y).toFinset ∪ (D.supp x (D.v i)).toFinset ∪
    (D.supp (D.v i) y).toFinset)
  have hi : i ∈ s := by simp [s]
  rw [← D.finite_sum x y s (by simp [s]; grind),
    ← D.finite_sum x (D.v i) s (by simp [s]; grind),
    ← D.finite_sum (D.v i) y s (by simp [s]; grind)]
  have hp : ∑ k ∈ s.erase i, D.cost x y k =
      ∑ k ∈ s.erase i, (D.cost x (D.v i) k + D.cost (D.v i) y k) :=
    Finset.sum_congr rfl (fun k hk => D.segment x y i k (Finset.ne_of_mem_erase hk) hx hy large)
  rw [Finset.sum_add_distrib] at hp
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ (D.cost x (D.v i)) hi,
    ← Finset.sum_erase_add _ (D.cost (D.v i) y) hi, hp]
  simp only [cost, hx, hy, or_self, ite_false, or_true, true_or, ite_true]
  omega

/-- At most one axis projects the inserted point off both endpoints and far from `x`. -/
def penalty (x y z : X) (k : I) : Prop :=
  x ≠ D.v k ∧ y ≠ D.v k ∧ z ≠ D.v k ∧ 4 * D.m < |D.p k y - D.p k x| ∧
  2 * D.m < |D.p k x - D.p k z| ∧ D.p k y ≠ D.p k z

theorem unique_penalty (x y z : X) (i j : I)
    (hi : D.penalty x y z i) (hj : D.penalty x y z j) : i = j := by
  by_contra h
  obtain ⟨ix, iy, iz, ia, ib, ie⟩ := hi
  obtain ⟨jx, jy, jz, ja, jb, je⟩ := hj
  have hm := D.pos
  by_cases hx : D.m < |D.p i x - D.p i (D.v j)|
  · have e := D.shadow i j h x ix hx
    apply ie
    rw [e] at ja jb
    exact (D.shadow j i (Ne.symm h) y jy (by omega)).trans
      (D.shadow j i (Ne.symm h) z jz (by rw [abs_sub_comm]; omega)).symm
  · have eq : D.p j z = D.p j (D.v i) := D.shadow i j h z iz (by
      simp only [Int.abs_eq_natAbs] at ib hx ⊢; omega)
    exact je ((D.shadow i j h y iy (by
      simp only [Int.abs_eq_natAbs] at ia hx ⊢; omega)).trans eq.symm)

theorem exceptions (x y z : X) (a : I) : ∃ i, ∀ k, D.penalty x y z k → k = i := by
  by_cases h : ∃ i, D.penalty x y z i
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun k hk => D.unique_penalty x y z k i hk hi⟩
  · exact ⟨a, fun k hk => (h ⟨k, hk⟩).elim⟩

theorem atom (x y z : X) (k : I) (hz : z ≠ D.v k)
    (hx : ¬ D.penalty x y z k) (hy : ¬ D.penalty y x z k) :
    D.cost x y k ≤ D.cost x z k + D.cost z y k := by
  by_cases hn : x = D.v k ∨ y = D.v k
  · have := D.cost_nn x z k; have := D.cost_nn z y k
    rw [show D.cost x y k = 0 by simp [cost, hn]]; omega
  obtain ⟨h1, h2⟩ := not_or.mp hn
  simp only [penalty, h1, h2, hz, ne_eq, not_false_eq_true, true_and] at hx hy
  simp only [cost, h1, h2, hz, or_self, ite_false]
  simp only [Int.abs_eq_natAbs] at hx hy ⊢
  omega

theorem loose (x y z : X) (k : I) (hz : z ≠ D.v k) :
    D.cost x y k ≤ D.cost x z k + D.cost z y k + 4 * D.m := by
  have := D.pos
  by_cases hn : x = D.v k ∨ y = D.v k
  · have := D.cost_nn x z k; have := D.cost_nn z y k
    rw [show D.cost x y k = 0 by simp [cost, hn]]; omega
  obtain ⟨h1, h2⟩ := not_or.mp hn
  simp only [cost, hz, h1, h2, or_self, ite_false, Int.abs_eq_natAbs]
  omega

theorem triangle (x y : X) (i : I) (s : Finset I) (hn : i ∉ s) :
    ∑ k ∈ s, D.cost x y k ≤ ∑ k ∈ s, D.cost x (D.v i) k +
      ∑ k ∈ s, D.cost (D.v i) y k + 8 * D.m := by
  classical
  obtain ⟨a, ha⟩ := D.exceptions x y (D.v i) i
  obtain ⟨b, hb⟩ := D.exceptions y x (D.v i) i
  let tax (l k : I) : ℤ := if k = l then 4 * D.m else 0
  have ht (l : I) : ∑ k ∈ s, tax l k ≤ 4 * D.m := by
    simp [tax]; have := D.pos; split <;> omega
  have h : ∑ k ∈ s, D.cost x y k ≤
      ∑ k ∈ s, (D.cost x (D.v i) k + D.cost (D.v i) y k + tax a k + tax b k) := by
    apply Finset.sum_le_sum
    intro k hk
    have ne : D.v i ≠ D.v k := D.inj.ne (by rintro rfl; contradiction)
    have hu := D.loose x y (D.v i) k ne
    have := D.pos
    unfold tax
    split_ifs with h1 h2 h3 <;> try omega
    have := D.atom x y (D.v i) k ne (fun h => h1 (ha k h)) (fun h => h3 (hb k h))
    omega
  simp only [Finset.sum_add_distrib] at h
  have := ht a; have := ht b; omega

theorem bound (x y : X) (i : I) :
    D.dist x y ≤ D.dist x (D.v i) + D.dist (D.v i) y + |D.p i y - D.p i x| + 16 * D.m := by
  classical
  let s := insert i (D.supp x y).toFinset
  have hi : i ∈ s := by simp [s]
  rw [← D.finite_sum x y s (by simp [s]), ← Finset.sum_erase_add _ _ hi]
  have h := D.triangle x y i (s.erase i) (Finset.notMem_erase _ _)
  have h1 := D.sum_le x (D.v i) (s.erase i)
  have h2 := D.sum_le (D.v i) y (s.erase i)
  have h3 : D.cost x y i ≤ |D.p i y - D.p i x| := by
    have := D.pos; have := abs_nonneg (D.p i y - D.p i x); unfold cost; split <;> omega
  have := D.pos; omega

theorem carry (x y z : X) (i : I) (hz : z ≠ D.v i) (hy : y ≠ D.v i) :
    D.cost x y i ≤ |D.p i z - D.p i x| + D.cost z y i := by
  by_cases hx : x = D.v i
  · have := D.cost_nn z y i; have := abs_nonneg (D.p i z - D.p i x)
    rw [show D.cost x y i = 0 by simp [cost, hx]]; omega
  simp only [cost, hx, hy, hz, or_self, ite_false, Int.abs_eq_natAbs]
  omega

theorem double_bound (x y : X) (i j : I) (ne : i ≠ j) (hx : x ≠ D.v j) (hy : y ≠ D.v i) :
    D.dist x y ≤ D.dist x (D.v i) + D.dist (D.v i) (D.v j) + D.dist (D.v j) y +
      |D.p i (D.v j) - D.p i x| + |D.p j y - D.p j (D.v i)| + 32 * D.m := by
  classical
  let s := insert i (insert j (D.supp x y).toFinset)
  let t := (s.erase i).erase j
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s.erase i := by simp [s, ne.symm]
  have ti : i ∉ t := by simp [t]
  have tj : j ∉ t := by simp [t]
  have ha := D.triangle x y i t ti
  have hb := D.triangle (D.v i) y j t tj
  have h1 := D.sum_le x (D.v i) (insert j t)
  have h2 := D.sum_le (D.v j) y (insert i t)
  have h3 := D.sum_le (D.v i) (D.v j) t
  rw [Finset.sum_insert tj] at h1
  rw [Finset.sum_insert ti] at h2
  have h4 := D.carry x y (D.v j) i (D.inj.ne ne.symm) hy
  have h5 := D.carry y x (D.v i) j (D.inj.ne ne) hx
  rw [D.cost_swap y x, D.cost_swap (D.v i) x, abs_sub_comm] at h5
  rw [← D.finite_sum x y s (by simp [s]; grind), ← Finset.sum_erase_add _ _ hi,
    ← Finset.sum_erase_add _ _ hj]
  dsimp [t] at ha hb h1 h2 h3
  have := D.pos; omega

theorem double_exact (x y : X) (i j : I) (ne : i ≠ j) (hx : x ≠ D.v i)
    (hy : y ≠ D.v i) (hz : y ≠ D.v j) (h1 : 4 * D.m < |D.p i (D.v j) - D.p i x|)
    (h2 : 4 * D.m < |D.p j y - D.p j (D.v i)|) :
    D.dist x y = D.dist x (D.v i) + D.dist (D.v i) (D.v j) + D.dist (D.v j) y +
      |D.p i (D.v j) - D.p i x| + |D.p j y - D.p j (D.v i)| - 2 * (4 * D.m) := by
  have he := D.shadow j i ne.symm y hz (by have := D.pos; omega)
  rw [D.exact_split x y i hx hy (by rw [he]; exact h1), he,
      D.exact_split (D.v i) y j (D.inj.ne ne) hz h2]
  omega

end Projection

/-- Strong integer projections, equivariant under left translation, on the cosets of `b`. -/
structure Frame (b : B) where
  I : Type
  X : Type
  D : Projection I X
  pt : B → X
  idx : B → I
  disj : ∀ x i, pt x ≠ D.v i
  index : ∀ g h, idx g = idx h ↔ ∃ k : ℤ, g = h * b ^ k
  along : ∀ g x (k : ℤ), D.p (idx g) (pt (g * b ^ k * g⁻¹ * x)) = D.p (idx g) (pt x) + k
  equiv : ∀ a, ∃ σ : I ≃ I, ∀ x y i,
    D.cost (pt (a*x)) (pt (a*y)) (σ i) = D.cost (pt x) (pt y) i
  lateral : ∀ g (k : ℤ), ∃ σ : I ≃ I, ∀ x i,
    D.cost (pt (g * b ^ k * g⁻¹ * x)) (D.v (idx g)) (σ i) = D.cost (pt x) (D.v (idx g)) i

namespace Frame
variable {b : B} (A : Frame b)

theorem left (x y : B) :
    A.D.dist (A.pt 1) (A.pt (x⁻¹ * y)) = A.D.dist (A.pt x) (A.pt y) := by
  obtain ⟨σ, hs⟩ := A.equiv x⁻¹
  unfold Projection.dist
  rw [← finsum_comp_equiv σ]
  have ht := hs x y
  rw [inv_mul_cancel] at ht
  exact congrArg (fun f : A.I → ℤ => ∑ᶠ i, f i) (funext ht)

def axes : Axes b where
  c := 4 * A.D.m
  hc := by have := A.D.pos; omega
  len := fun x => (A.D.dist (A.pt 1) (A.pt x)).toNat
  zero := by
    have h : A.D.cost (A.pt 1) (A.pt 1) = 0 := by
      funext i; simp [Projection.cost, A.D.pos.le]
    simp [Projection.dist, h]
  p := fun g x => A.D.p (A.idx g) (A.pt x)
  side := fun g x => A.D.dist (A.pt x) (A.D.v (A.idx g))
  foot := fun g h => A.D.p (A.idx g) (A.D.v (A.idx h))
  bridge := fun g h => A.D.dist (A.D.v (A.idx g)) (A.D.v (A.idx h))
  same := by intro g h he x; rw [(A.index g h).mpr he]
  shift := A.along
  fixed := by
    intro g x k
    obtain ⟨σ, hs⟩ := A.lateral g k
    unfold Projection.dist
    rw [← finsum_comp_equiv σ]
    exact congrArg (fun f : A.I → ℤ => ∑ᶠ i, f i) (funext (hs x))
  shadow := by
    intro g h he x ht
    exact A.D.shadow _ _ (mt (A.index g h).mp he) _ (A.disj _ _) (by have := A.D.pos; omega)
  one_le := by
    intro g x y
    rw [Int.toNat_of_nonneg (A.D.nn _ _), A.left, A.D.swap (A.pt y)]
    have := A.D.bound (A.pt x) (A.pt y) (A.idx g); omega
  one_eq := by
    intro g x y h
    rw [Int.toNat_of_nonneg (A.D.nn _ _), A.left, A.D.swap (A.pt y)]
    exact A.D.exact_split _ _ _ (A.disj _ _) (A.disj _ _) h
  two_le := by
    intro g h ne x y
    rw [Int.toNat_of_nonneg (A.D.nn _ _), A.left, A.D.swap (A.pt y)]
    have := A.D.double_bound _ _ _ _ (mt (A.index g h).mp ne) (A.disj x _) (A.disj y _)
    omega
  two_eq := by
    intro g h ne x y h1 h2
    rw [Int.toNat_of_nonneg (A.D.nn _ _), A.left, A.D.swap (A.pt y)]
    exact A.D.double_exact _ _ _ _ (mt (A.index g h).mp ne) (A.disj x _) (A.disj y _)
      (A.disj y _) h1 h2

end Frame

open scoped NNReal ENNReal
open ProjectionComplex

/-- The coarse version needs only inequalities, not exact constancy of shadows. -/
structure Coarse (X : Type) where
  p : X → X → ℤ
  m : ℕ
  pos : 0 < m
  shadow : ∀ i j, i ≠ j → ∀ x, x ≠ i → x ≠ j →
    m < (p i x - p i j).natAbs → (p j x - p j i).natAbs ≤ m
  finite : ∀ x y, Set.Finite {i | x ≠ i ∧ y ≠ i ∧ m < (p i y - p i x).natAbs}

namespace Coarse
variable {X : Type} (P : Coarse X)

def raw (i x y : X) : ℝ≥0∞ := (P.p i y - P.p i x).natAbs

theorem axioms : ProjectionAxioms P.raw (P.m : ℝ≥0∞) where
  diagonal := by simp [raw]
  behrstock := by
    intro y x z hx hz hne h
    unfold raw at *
    exact_mod_cast P.shadow y x hx.symm z hz hne.symm (by exact_mod_cast h)
  finite := by
    intro x y
    apply (P.finite x y).subset
    rintro i ⟨hx, hy, h⟩
    unfold raw at h
    exact ⟨hx.symm, hy.symm, by exact_mod_cast h⟩
  symmetry := by
    intro i x y _ _
    unfold raw
    congr 1; omega
  triangle := by
    intro i x y z _ _ _
    unfold raw
    have h : (P.p i z - P.p i x).natAbs ≤
        (P.p i y - P.p i x).natAbs + (P.p i z - P.p i y).natAbs := by omega
    exact_mod_cast h

def Preserves (e : X ≃ X) : Prop := ∀ i x y, x ≠ i → y ≠ i →
  P.p (e i) (e y) - P.p (e i) (e x) = P.p i y - P.p i x

structure Rigid where
  p : X → X → ℤ
  close : ∀ i x, x ≠ i → (p i x - P.p i x).natAbs ≤ 4 * P.m
  equal : ∀ i j, i ≠ j → ∀ x, x ≠ i → x ≠ j →
    22 * P.m < (p i x - p i j).natAbs → p j x = p j i
  cov : ∀ e, P.Preserves e → ∀ i x, x ≠ i →
    p (e i) (e x) - P.p (e i) (e x) = p i x - P.p i x

theorem admits : Nonempty P.Rigid := by
  obtain ⟨d, hd, hb, he, _⟩ := exists_strongProjectionDistances_of_projectionAxioms.{0,0,0}
    (fun _ : X => ℤ) (P.m : ℝ≥0) P.raw (by simpa using P.axioms)
  let R (i x y : X) := ∀ z, z ≠ i → d i x z = d i y z
  let S (i x : X) := {k : ℤ | ∃ y, y ≠ i ∧ R i x y ∧ k = P.p i y}
  have low (i x y : X) (hx : x ≠ i) (hy : y ≠ i) :
      P.raw i x y ≤ d i x y + 2 * (P.m : ℝ≥0∞) := by
    simpa using tsub_le_iff_right.mp (hb i x y hx hy).1
  have close (i x y : X) (hx : x ≠ i) (hy : y ≠ i) (hr : R i x y) :
      (P.p i y - P.p i x).natAbs ≤ 4 * P.m := by
    have h := low i x y hx hy
    rw [hr y hy] at h
    have h1 : d i y y ≤ 2 * (P.m : ℝ≥0∞) := by
      simpa [raw] using (hb i y y hy hy).2
    have h2 := h.trans (add_le_add_left h1 _)
    unfold raw at h2
    norm_cast at h2
    omega
  have hfin (i x : X) (hx : x ≠ i) : (S i x).Finite := by
    apply (Set.finite_Icc (P.p i x - 4 * P.m) (P.p i x + 4 * P.m)).subset
    rintro _ ⟨y, hy, hr, rfl⟩
    have := close i x y hx hy hr
    exact ⟨by omega, by omega⟩
  have hem (i x : X) (hx : x ≠ i) : (S i x).Nonempty :=
    ⟨_, x, hx, fun _ _ => rfl, rfl⟩
  let p (i x : X) := sSup (S i x)
  have hmax (i x : X) (hx : x ≠ i) : p i x ∈ S i x := (hem i x hx).csSup_mem (hfin i x hx)
  have hc (i x : X) (hx : x ≠ i) : (p i x - P.p i x).natAbs ≤ 4 * P.m := by
    obtain ⟨y, hy, hr, hy'⟩ := hmax i x hx
    rw [hy']; exact close i x y hx hy hr
  refine ⟨p, hc, ?_, ?_⟩
  · intro i j hij x hxi hxj h
    have hl : 11 * ((P.m : ℝ≥0) : ℝ≥0∞) < d i j x := by
      by_contra! hd'
      have hh := (low i j x hij.symm hxi).trans
        (add_le_add_left hd' (2 * (P.m : ℝ≥0∞)))
      unfold raw at hh
      norm_cast at hh
      have := hc i j hij.symm; have := hc i x hxi
      omega
    have hR : R j x i := by
      apply hd.strong i x j hxi hij.symm hxj
      rwa [hd.symmetry _ _ _ hxi hij.symm]
    have eq : S j x = S j i := by
      ext k
      constructor
      · rintro ⟨y, hy, hr, rfl⟩
        exact ⟨y, hy, fun z hz => (hR z hz).symm.trans (hr z hz), rfl⟩
      · rintro ⟨y, hy, hr, rfl⟩
        exact ⟨y, hy, fun z hz => (hR z hz).trans (hr z hz), rfl⟩
    exact congrArg sSup eq
  · intro e hpr i x hx
    have hle := he e (by intro a b c hb hc; unfold raw; rw [hpr a b c hb hc])
    have hex (y : X) : R (e i) (e x) (e y) ↔ R i x y := by
      constructor
      · intro hr z hz
        rw [← hle i x z, ← hle i y z]; exact hr _ (e.injective.ne hz)
      · intro hr z hz
        obtain ⟨w, rfl⟩ := e.surjective z
        rw [hle, hle]; exact hr _ (fun h => hz (congrArg e h))
    have he' := e.injective.ne hx
    obtain ⟨y, hy, hr, hpy⟩ := hmax i x hx
    obtain ⟨w, hw, hs, hpw⟩ := hmax (e i) (e x) he'
    obtain ⟨z, rfl⟩ := e.surjective w
    have hz : z ≠ i := fun h => hw (congrArg e h)
    have h1 : P.p i z ≤ p i x := le_csSup (hfin i x hx).bddAbove
      ⟨z, hz, (hex z).mp hs, rfl⟩
    have h2 : P.p (e i) (e y) ≤ p (e i) (e x) := le_csSup (hfin _ _ he').bddAbove
      ⟨e y, e.injective.ne hy, (hex y).mpr hr, rfl⟩
    have := hpr i x y hx hy; have := hpr i x z hx hz; omega

end Coarse

structure CoarseFrame (b : B) where
  I : Type
  X : Type
  P : Coarse X
  v : I → X
  inj : Function.Injective v
  pt : B → X
  idx : B → I
  disj : ∀ x i, pt x ≠ v i
  index : ∀ g h, idx g = idx h ↔ ∃ k : ℤ, g = h * b ^ k
  along : ∀ g x (k : ℤ), P.p (v (idx g)) (pt (g * b ^ k * g⁻¹ * x)) = P.p (v (idx g)) (pt x) + k
  translate : ∀ a : B, ∃ (e : X ≃ X) (σ : I ≃ I), P.Preserves e ∧
    (∀ x, e (pt x) = pt (a*x)) ∧ (∀ i, e (v i) = v (σ i)) ∧ (∀ g, σ (idx g) = idx (a*g))

namespace CoarseFrame
variable {b : B} (A : CoarseFrame b) (D : A.P.Rigid)

def projection : Projection A.I A.X where
  v := A.v
  inj := A.inj
  p := fun i x => D.p (A.v i) x
  m := 22 * A.P.m
  pos := by have := A.P.pos; omega
  shadow := by
    intro i j h x he hx
    by_cases hn : x = A.v j
    · rw [hn] at hx; have := A.P.pos; simp at hx; omega
    exact D.equal _ _ (A.inj.ne h) x he hn (by rw [Int.abs_eq_natAbs] at hx; omega)
  finite := by
    intro x y
    apply ((A.P.finite x y).preimage (Set.injOn_of_injective A.inj)).subset
    rintro i ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    have h1 := D.close (A.v i) x hx
    have h2 := D.close (A.v i) y hy
    rw [Int.abs_eq_natAbs] at h; omega

theorem cost_eq (e : A.X ≃ A.X) (σ : A.I ≃ A.I) (hp : A.P.Preserves e)
    (hv : ∀ i, e (A.v i) = A.v (σ i)) (x y : A.X) (i : A.I) :
    (A.projection D).cost (e x) (e y) (σ i) = (A.projection D).cost x y i := by
  classical
  simp only [Projection.cost, projection, ← hv, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : x = A.v i ∨ y = A.v i
  · simp [h]
  obtain ⟨hx, hy⟩ := not_or.mp h
  have h1 := D.cov e hp _ x hx
  have h2 := D.cov e hp _ y hy
  have h3 := hp _ _ _ hx hy
  have eq : D.p (e (A.v i)) (e y) - D.p (e (A.v i)) (e x) =
      D.p (A.v i) y - D.p (A.v i) x := by omega
  simp [eq, h]

theorem fixed_idx (g : B) (k : ℤ) : A.idx (g * b ^ k * g⁻¹ * g) = A.idx g := by
  exact (A.index _ _).mpr ⟨k, by simp⟩

def strong (D : A.P.Rigid) : Frame b where
  I := A.I
  X := A.X
  D := A.projection D
  pt := A.pt
  idx := A.idx
  disj := A.disj
  index := A.index
  along := by
    intro g x k
    obtain ⟨e, σ, hp, ht, hv, hs⟩ := A.translate (g * b ^ k * g⁻¹)
    have h := D.cov e hp (A.v (A.idx g)) _ (A.disj x _)
    rw [ht, hv, hs, A.fixed_idx, A.along] at h
    change D.p _ _ = D.p _ _ + k
    omega
  equiv := by
    intro a
    obtain ⟨e, σ, hp, ht, hv, hs⟩ := A.translate a
    refine ⟨σ, fun x y i => ?_⟩
    rw [← ht, ← ht]
    exact A.cost_eq D e σ hp hv _ _ _
  lateral := by
    intro g k
    obtain ⟨e, σ, hp, ht, hv, hs⟩ := A.translate (g * b ^ k * g⁻¹)
    refine ⟨σ, fun x i => ?_⟩
    have h := A.cost_eq D e σ hp hv (A.pt x) (A.v (A.idx g)) i
    rw [ht, hv, hs, A.fixed_idx] at h
    exact h

theorem exists_frame (A : CoarseFrame b) : Nonempty (Frame b) :=
  A.P.admits.elim fun d => ⟨A.strong d⟩

end CoarseFrame

/-- A gate is a single integer coordinate on the group. Away from the main
axis it is constant on right multiplication by the period. -/
structure Gate (b : B) where
  p : B → ℤ
  m : ℕ
  pos : 0 < m
  shift : ∀ (k : ℤ) g, p (b ^ k * g) = k + p g
  right : ∀ g, (¬ ∃ k : ℤ, g = b ^ k) → ∀ k : ℤ, p (g * b ^ k) = p g
  separate : ∀ g, (¬ ∃ k : ℤ, g = b ^ k) → ∀ x,
    m < (p x - p g).natAbs → (p (g⁻¹ * x) - p g⁻¹).natAbs ≤ m
  finite : ∀ x, Set.Finite {g | p g = 0 ∧ m < (p (g*x)).natAbs}

namespace Gate
variable {b : B} (D : Gate b)

abbrev Axis := {g : B // D.p g⁻¹ = 0}
abbrev Space := B ⊕ D.Axis

def line (g : B) : D.Axis := ⟨g * b ^ D.p g⁻¹, by rw [mul_inv_rev, ← zpow_neg, D.shift]; omega⟩

theorem line_pow (g : B) (k : ℤ) : D.line (g * b ^ k) = D.line g := by
  apply Subtype.ext
  change g * b ^ k * b ^ D.p (g * b ^ k)⁻¹ = g * b ^ D.p g⁻¹
  rw [mul_inv_rev, ← zpow_neg, D.shift, mul_assoc, ← zpow_add, add_neg_cancel_left]

@[simp] theorem line_val (i : D.Axis) : D.line i.val = i := by
  apply Subtype.ext
  simp [line, i.property]

theorem line_iff (g h : B) : D.line g = D.line h ↔ ∃ k : ℤ, g = h * b ^ k := by
  constructor
  · intro h1
    have he : g * b ^ D.p g⁻¹ = h * b ^ D.p h⁻¹ := congrArg Subtype.val h1
    exact ⟨D.p h⁻¹ - D.p g⁻¹, by rw [zpow_sub, ← mul_assoc, ← he, mul_inv_cancel_right]⟩
  · rintro ⟨k, rfl⟩; exact D.line_pow h k

theorem diff (i j : D.Axis) (h : i ≠ j) : ¬ ∃ k : ℤ, i.val⁻¹ * j.val = b ^ k := by
  rintro ⟨k, hk⟩
  have he := (D.line_iff j.val i.val).mpr ⟨k, inv_mul_eq_iff_eq_mul.mp hk⟩
  exact h (by simpa using he.symm)

def rep : D.Space → B := Sum.elim id Subtype.val

def proj : D.Space → D.Space → ℤ
  | .inl _, _ => 0
  | .inr i, x => D.p (i.val⁻¹ * D.rep x)

def coarse : Coarse D.Space where
  p := D.proj
  m := D.m
  pos := D.pos
  shadow := by
    intro i j h x _ _ hx
    cases i with
    | inl a => simp [proj] at hx
    | inr i =>
      cases j with
      | inl a => simp [proj]
      | inr j =>
        have hn : i ≠ j := fun e => h (congrArg Sum.inr e)
        have hp := D.separate _ (D.diff i j hn) (i.val⁻¹ * D.rep x) hx
        simpa [proj, rep, mul_assoc] using hp
  finite := by
    intro x y
    let f (g : B) : D.Space := .inr (D.line (D.rep x * g⁻¹))
    apply ((D.finite ((D.rep x)⁻¹ * D.rep y)).image f).subset
    rintro (a|i) ⟨_, _, h⟩
    · simp [proj] at h
    let k := D.p (i.val⁻¹ * D.rep x)
    refine ⟨b ^ (-k) * (i.val⁻¹ * D.rep x), ⟨by rw [D.shift]; dsimp [k]; omega, ?_⟩, ?_⟩
    · rw [mul_assoc, D.shift]
      simp only [mul_assoc, mul_inv_cancel_left, neg_add_eq_sub, k]
      exact h
    · simp [f, ← zpow_neg, ← mul_assoc, D.line_pow]

def perm (a : B) : D.Axis ≃ D.Axis where
  toFun i := D.line (a*i.val)
  invFun i := D.line (a⁻¹*i.val)
  left_inv i := by
    change D.line (a⁻¹ * (a * i.val * b ^ _)) = i
    rw [← mul_assoc, inv_mul_cancel_left, D.line_pow, D.line_val]
  right_inv i := by
    change D.line (a * (a⁻¹ * i.val * b ^ _)) = i
    rw [← mul_assoc, mul_inv_cancel_left, D.line_pow, D.line_val]

def move (a : B) : D.Space ≃ D.Space := (Equiv.mulLeft a).sumCongr (D.perm a)

theorem transport (a : B) (i : D.Axis) (x : D.Space) (hx : x ≠ .inr i) :
    D.proj (D.move a (.inr i)) (D.move a x) =
      - D.p (a*i.val)⁻¹ + D.proj (.inr i) x := by
  change D.p ((a * i.val * b ^ D.p (a * i.val)⁻¹)⁻¹ * D.rep (D.move a x)) = _
  rw [mul_inv_rev, ← zpow_neg, mul_assoc, D.shift]
  congr 1
  cases x with
  | inl t => change D.p ((a * i.val)⁻¹ * (a*t)) = D.p (i.val⁻¹*t); simp [mul_assoc]
  | inr j =>
    change D.p ((a*i.val)⁻¹ * (a*j.val * b ^ _)) = D.p (i.val⁻¹ * j.val)
    rw [← mul_assoc, mul_inv_rev, mul_assoc i.val⁻¹, inv_mul_cancel_left]
    exact D.right _ (D.diff i j (fun e => hx (congrArg Sum.inr e.symm))) _

def frame : CoarseFrame b where
  I := D.Axis
  X := D.Space
  P := D.coarse
  v := Sum.inr
  inj := Sum.inr_injective
  pt := Sum.inl
  idx := D.line
  disj := by simp
  index := D.line_iff
  along := by
    intro g x k
    change D.p ((g * b ^ D.p g⁻¹)⁻¹ * (g * b ^ k * g⁻¹ * x)) =
      D.p ((g * b ^ D.p g⁻¹)⁻¹ * x) + k
    simp only [mul_inv_rev, ← zpow_neg, mul_assoc, D.shift, inv_mul_cancel_left]
    omega
  translate := by
    intro a
    refine ⟨D.move a, D.perm a, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
    · rintro (t|i) x y hx hy
      · rfl
      · change D.proj (D.move a (.inr i)) (D.move a y) -
          D.proj (D.move a (.inr i)) (D.move a x) = D.proj (.inr i) y - D.proj (.inr i) x
        rw [D.transport a i y hy, D.transport a i x hx]
        omega
    · intro g
      change D.line (a * (g * b ^ _)) = _
      rw [← mul_assoc, D.line_pow]

end Gate

/-- Length in the ordinary quotient, with a malnormal cyclic subgroup whose
orbit, on a suitable scale, is a rough geodesic. The four-point inequality is
written for the four points `1`, `x`, `x*y`, `x*y*z`. -/
structure Line (b : B) where
  L : B → ℤ
  c : ℤ
  pos : 0 < c
  proper : ∀ d, Set.Finite {g | L g ≤ d}
  nn : ∀ g, 0 ≤ L g
  inv : ∀ g, L g⁻¹ = L g
  tri : ∀ x y, L (x*y) ≤ L x + L y
  four : ∀ x y z, L (x*y) + L (y*z) ≤ max (L x + L z) (L (x*y*z) + L y) + c
  lo : ∀ i : ℤ, |i| - c ≤ L (b ^ i)
  hi : ∀ i : ℤ, L (b ^ i) ≤ |i| + c
  mal : ∀ g, (¬ ∃ k : ℤ, g = b ^ k) → ∀ i j : ℤ, b ^ i * g * b ^ j = g → i = 0

namespace Line
variable {b : B} (D : Line b)

def minimal (g : B) := ∀ i j : ℤ, D.L g ≤ D.L (b ^ i * g * b ^ j)

theorem min_inv {g : B} (h : D.minimal g) : D.minimal g⁻¹ := by
  intro i j
  have := h (-j) (-i)
  rw [D.inv, ← D.inv (b ^ i * g⁻¹ * b ^ j)]
  simpa [mul_assoc] using this

theorem left_min {g : B} (h : D.minimal g) (i : ℤ) :
    D.L g + |i| - 12*D.c ≤ D.L (b ^ i * g) := by
  have hc := D.pos
  have hm (j : ℤ) : D.L g ≤ D.L (b ^ j * g) := by simpa using h j 0
  by_cases hs : |i| ≤ 8*D.c
  · have := hm i; omega
  let j := if i < 0 then -(5*D.c) else 5*D.c
  have hj : |j| = 5*D.c ∧ |i-j| = |i| - 5*D.c := by
    unfold j; simp only [Int.abs_eq_natAbs] at hs ⊢; split <;> omega
  have h1 := D.four (b ^ (i-j)) (b ^ j) g
  rw [← zpow_add, sub_add_cancel] at h1
  have := D.lo i; have := D.hi (i-j); have := D.hi j; have := hm j
  omega

theorem right_min {g : B} (h : D.minimal g) (i : ℤ) :
    D.L g + |i| - 12*D.c ≤ D.L (g * b ^ i) := by
  rw [← D.inv (g * b ^ i), mul_inv_rev, ← zpow_neg]
  simpa [D.inv] using D.left_min (D.min_inv h) (-i)

theorem far_min {g : B} (h : D.minimal g) (hg : 20 * D.c < D.L g) (i j : ℤ) :
    D.L g + |i| + |j| - 25*D.c ≤ D.L (b ^ i * g * b ^ j) := by
  have := D.left_min h i; have := D.right_min h j
  have := D.hi i; have := D.hi j
  have := D.four (b ^ i) g (b ^ j)
  have := D.pos; omega

theorem escape (g : B) (hg : ¬ ∃ k : ℤ, g = b ^ k) (C : ℤ) :
    ∃ r : ℤ, 0 < r ∧ ∀ i j : ℤ, r ≤ |i| → C < D.L (b ^ i * g * b ^ j) := by
  let S := {x : B | D.L x ≤ C ∧ ∃ i j : ℤ, b ^ i * g * b ^ j = x}
  have hf : S.Finite := (D.proper C).subset (fun _ hx => hx.1)
  have hex : ∀ x : S, ∃ i j : ℤ, b ^ i * g * b ^ j = x.val := fun x => x.property.2
  choose a d hd using hex
  have := hf.fintype
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x => |a x|)).bddAbove
  refine ⟨max 1 (r+1), by omega, ?_⟩
  intro i j hi
  by_contra! ht
  let x : S := ⟨_, ht, i, j, rfl⟩
  have he : b ^ a x * g * b ^ d x = b ^ i * g * b ^ j := hd x
  have hu := D.mal g hg (a x - i) (d x - j) (by
    rw [sub_eq_neg_add, zpow_add, zpow_sub, mul_assoc, mul_assoc, ← mul_assoc (b ^ a x),
      ← mul_assoc (b ^ a x * g), he, mul_inv_cancel_right, zpow_neg, inv_mul_cancel_left])
  have hh : |a x| ≤ r := hr ⟨x, rfl⟩
  rw [show a x = i by omega] at hh
  omega

theorem growth : ∃ C : ℤ, D.c ≤ C ∧ ∀ g, (¬ ∃ k : ℤ, g = b ^ k) → D.minimal g →
    ∀ i j : ℤ, D.L g + |i| + |j| - C ≤ D.L (b ^ i * g * b ^ j) := by
  let S := {g : B | D.L g ≤ 20 * D.c ∧ ¬ ∃ k : ℤ, g = b ^ k}
  have hf : S.Finite := (D.proper _).subset (fun _ hx => hx.1)
  have : Fintype S := hf.fintype
  choose r hr he using fun g : S => D.escape g.val g.property.2 (50 * D.c)
  obtain ⟨R, hR⟩ := (Set.finite_range r).bddAbove
  let T := max R 1
  have ht : 1 ≤ T := le_max_right _ _
  have hc := D.pos
  refine ⟨2*T + 30*D.c, by omega, ?_⟩
  intro g hg hm i j
  by_cases hl : 20 * D.c < D.L g
  · have := D.far_min hm hl i j; omega
  by_cases hs : |i| < T
  · have hh := D.tri (b ^ i)⁻¹ (b ^ i * g * b ^ j)
    rw [← mul_assoc, inv_mul_cancel_left, D.inv] at hh
    have := D.hi i; have := D.right_min hm j; omega
  by_cases hs' : |j| < T
  · have hh := D.tri (b ^ i * g * b ^ j) (b ^ j)⁻¹
    rw [mul_inv_cancel_right, D.inv] at hh
    have := D.hi j; have := D.left_min hm i; omega
  have cut (u : ℤ) (hu : ¬ |u| < T) : ∃ v : ℤ, |v| = T ∧ |u-v| = |u| - T := by
    refine ⟨if u < 0 then -T else T, ?_⟩
    simp only [Int.abs_eq_natAbs] at hu ⊢; split <;> omega
  obtain ⟨k, hk, hki⟩ := cut i hs
  obtain ⟨l, hl', hlj⟩ := cut j hs'
  let w : S := ⟨g, le_of_not_gt hl, hg⟩
  have hrw : r w ≤ R := hR ⟨w, rfl⟩
  have he' : 50 * D.c < D.L (b ^ k * g * b ^ l) :=
    he w k l (by rw [hk]; exact hrw.trans (le_max_left _ _))
  have hmid : |i| - T + 40 * D.c ≤ D.L (b ^ i * g * b ^ l) := by
    have h1 := D.four (b ^ (i-k)) (b ^ k) (g * b ^ l)
    rw [← zpow_add, sub_add_cancel, ← mul_assoc, ← mul_assoc] at h1
    have := D.tri g (b ^ l); have := D.hi l; have := D.hi k
    have := D.hi (i-k); have := D.lo i; omega
  have h2 := D.four (b ^ i * g) (b ^ l) (b ^ (j-l))
  rw [← zpow_add, add_sub_cancel, mul_assoc (b ^ i * g), ← zpow_add, add_sub_cancel] at h2
  have := D.tri (b ^ i) g; have := D.hi i; have := D.hi (j-l)
  have := D.lo j; have := D.hi l; omega

def candidate (g : B) (i : ℤ) : Prop := g = b ^ i ∨
  ((¬ ∃ k : ℤ, g = b ^ k) ∧ ∃ j : ℤ, D.minimal (b ^ (-i) * g * b ^ j))

theorem has_candidate (g : B) : ∃ i : ℤ, D.candidate g i := by
  by_cases h : ∃ k : ℤ, g = b ^ k
  · obtain ⟨k, hk⟩ := h; exact ⟨k, Or.inl hk⟩
  let P (n : ℤ) := ∃ i j : ℤ, D.L (b ^ (-i) * g * b ^ j) = n
  have he : ∃ n, P n := ⟨_, 0, 0, rfl⟩
  obtain ⟨_, ⟨i, j, rfl⟩, hm⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, by rintro _ ⟨i, j, rfl⟩; exact D.nn _⟩ he
  refine ⟨i, Or.inr ⟨h, j, ?_⟩⟩
  intro u v
  apply hm
  exact ⟨i-u, j+v, by simp [sub_eq_add_neg, zpow_add, mul_assoc]⟩

theorem outside {g : B} (h : ¬ ∃ k : ℤ, g = b ^ k) (i j : ℤ) :
    ¬ ∃ k : ℤ, b ^ i * g * b ^ j = b ^ k := by
  rintro ⟨k, hk⟩
  apply h
  refine ⟨-i + k + -j, ?_⟩
  rw [zpow_add, zpow_add, ← hk, zpow_neg, zpow_neg, ← mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel_right]

theorem cand_shift {g : B} {i : ℤ} (h : D.candidate g i) (k : ℤ) :
    D.candidate (b ^ k * g) (k + i) := by
  rcases h with h | ⟨h, j, hm⟩
  · exact Or.inl (by rw [zpow_add, h])
  · refine Or.inr ⟨by simpa using outside h k 0, j, ?_⟩
    rw [← mul_assoc, ← zpow_add, show -(k+i)+k = -i by omega]
    exact hm

theorem cand_right {g : B} {i : ℤ} (hg : ¬ ∃ k : ℤ, g = b ^ k) (h : D.candidate g i) (k : ℤ) :
    D.candidate (g * b ^ k) i := by
  rcases h with h | ⟨_, j, hm⟩
  · exact (hg ⟨i, h⟩).elim
  · refine Or.inr ⟨by simpa using outside hg 0 k, j-k, ?_⟩
    rw [← mul_assoc, mul_assoc _ (b ^ k), ← zpow_add, add_sub_cancel]
    exact hm

theorem linear : ∃ C : ℤ, D.c ≤ C ∧ ∀ g i, D.candidate g i → ∀ k : ℤ,
    D.L g - |i| + |k+i| - C ≤ D.L (b ^ k * g) ∧
    D.L (b ^ k * g) ≤ D.L g - |i| + |k+i| + C := by
  obtain ⟨C, hc, hC⟩ := D.growth
  have := D.pos
  refine ⟨C + 2*D.c, by omega, ?_⟩
  intro g i h k
  rcases h with rfl | ⟨hg, j, hm⟩
  · rw [← zpow_add]
    have := D.lo (k+i); have := D.hi (k+i); have := D.lo i; have := D.hi i; omega
  let u := b ^ (-i) * g * b ^ j
  have bounds (l : ℤ) : D.L u + |l| + |j| - C ≤ D.L (b ^ l * u * b ^ (-j)) ∧
      D.L (b ^ l * u * b ^ (-j)) ≤ D.L u + |l| + |j| + 2*D.c := by
    have hh := hC u (outside hg _ _) hm l (-j)
    have := D.tri (b ^ l) u; have := D.tri (b ^ l * u) (b ^ (-j))
    have := D.hi l; have := D.hi (-j); rw [abs_neg] at hh this; omega
  have h1 := bounds i; have h2 := bounds (k+i)
  simp [u, zpow_add, mul_assoc] at h1 h2
  omega

theorem coord : ∃ (p : B → ℤ) (C : ℤ), D.c ≤ C ∧
    (∀ g k, p (b ^ (k : ℤ) * g) = k + p g) ∧
    (∀ g, (¬ ∃ k : ℤ, g = b ^ k) → ∀ k : ℤ, p (g * b ^ k) = p g) ∧
    ∀ g (k : ℤ), D.L g - |p g| + |k + p g| - C ≤ D.L (b ^ k * g) ∧
      D.L (b ^ k * g) ≤ D.L g - |p g| + |k + p g| + C := by
  obtain ⟨C, hc, hC⟩ := D.linear
  have ex (g : B) : ∃ i, D.candidate g i ∧ ∀ j, D.candidate g j → i ≤ j := by
    refine Int.exists_least_of_bdd ⟨-D.L g - C, ?_⟩ (D.has_candidate g)
    intro z hz
    have h1 := (hC g z hz (-z)).2
    have := D.nn (b ^ (-z) * g)
    rw [neg_add_cancel, abs_zero] at h1
    simp only [Int.abs_eq_natAbs] at h1; omega
  choose p hp hmin using ex
  refine ⟨p, C, hc, ?_, ?_, fun g => hC _ _ (hp g)⟩
  · intro g k
    have hl := hmin _ _ (D.cand_shift (hp g) k)
    have hh := D.cand_shift (hp (b ^ k * g)) (-k)
    rw [zpow_neg, inv_mul_cancel_left] at hh
    have := hmin _ _ hh; omega
  · intro g hg k
    have hl := hmin _ _ (D.cand_right hg (hp g) k)
    have hh := D.cand_right (g := g * b ^ k) (by simpa using outside hg 0 k) (hp _) (-k)
    rw [zpow_neg, mul_inv_cancel_right] at hh
    exact le_antisymm hl (hmin _ _ hh)

structure Controlled (A : Gate b) : Prop where
  bound : D.c ≤ A.m
  linear : ∀ g (k : ℤ), D.L g - |A.p g| + |k + A.p g| - A.m ≤ D.L (b ^ k * g) ∧
    D.L (b ^ k * g) ≤ D.L g - |A.p g| + |k + A.p g| + A.m
  split : ∀ g x, A.p g = 0 → A.m < (A.p x).natAbs → D.L g + D.L x - A.m ≤ D.L (g⁻¹*x)

theorem controlled : ∃ A : Gate b, D.Controlled A := by
  obtain ⟨p, C, hc, hshift, hright, hL⟩ := D.coord
  have cpos := D.pos
  have splitL (g x : B) (h : p g = 0) (hx : 10*C < (p x).natAbs) :
      D.L g + D.L x - 4*C ≤ D.L (g⁻¹ * x) := by
    have h1 := (hL g (-p x)).1
    rw [h, abs_zero, add_zero, abs_neg, zpow_neg] at h1
    have he := D.inv (g⁻¹ * b ^ p x)
    rw [mul_inv_rev, inv_inv] at he
    rw [he] at h1
    have h2 := (hL x (-p x)).2
    rw [neg_add_cancel, abs_zero, zpow_neg] at h2
    have h3 := D.four g⁻¹ (b ^ p x) ((b ^ p x)⁻¹ * x)
    rw [mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left, D.inv] at h3
    have h4 := D.hi (p x)
    simp only [Int.abs_eq_natAbs] at h1 h2 h4; omega
  have sep (g x : B) (hg : ¬ ∃ k : ℤ, g = b ^ k) (h1 : p g = 0) (h2 : p g⁻¹ = 0)
      (hx : 10*C < (p x).natAbs) : (p (g⁻¹*x)).natAbs ≤ 10*C := by
    let j := p (g⁻¹*x)
    have ht := splitL (g * b ^ j) x (by rw [hright g hg, h1]) hx
    rw [mul_inv_rev, mul_assoc, ← zpow_neg] at ht
    have hh := (hL (g⁻¹ * x) (-j)).2
    change D.L (b ^ (-j) * (g⁻¹ * x)) ≤ D.L (g⁻¹ * x) - |j| + |-j+j| + C at hh
    rw [neg_add_cancel, abs_zero] at hh
    have h3 := (hL g⁻¹ (-j)).1
    rw [h2, abs_zero, add_zero, abs_neg, zpow_neg, ← mul_inv_rev, D.inv, D.inv] at h3
    have h4 := D.tri g⁻¹ x
    rw [D.inv] at h4
    change j.natAbs ≤ 10*C
    simp only [Int.abs_eq_natAbs] at hh h3; omega
  refine ⟨⟨p, (10*C).toNat, by omega, fun k g => hshift g k, hright, ?_, ?_⟩, ?_⟩
  · intro g hg x hx
    let a := -p g
    let d := p g⁻¹
    have h1 : p (b ^ a * g * b ^ d) = 0 := by
      rw [hright _ (by simpa using outside hg a 0), hshift]; unfold a; omega
    have hinv : ¬ ∃ k : ℤ, g⁻¹ = b ^ k := by
      rintro ⟨k, hk⟩; exact hg ⟨-k, by rw [zpow_neg, ← hk, inv_inv]⟩
    have h2 : p (b ^ a * g * b ^ d)⁻¹ = 0 := by
      rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, hshift, hright _ hinv]
      unfold d; omega
    have ht := sep _ (b ^ a * x) (outside hg a d) h1 h2 (by
      rw [hshift]; unfold a; rw [neg_add_eq_sub]; omega)
    rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left, ← zpow_neg, hshift,
      neg_add_eq_sub] at ht
    unfold d at ht; omega
  · intro x
    apply (D.proper (D.L x + 4*C)).subset
    rintro g ⟨hg, hx⟩
    have ht := splitL g (g*x) hg (by omega)
    rw [inv_mul_cancel_left] at ht
    have := D.nn (g*x)
    change D.L g ≤ _
    omega
  · constructor
    · dsimp; omega
    · intro g k
      dsimp
      have := hL g k
      omega
    · intro g x hg hx
      dsimp at hg hx ⊢
      have := splitL g x hg (by omega)
      omega

include D in
theorem gate : Nonempty (Gate b) := D.controlled.elim fun a _ => ⟨a⟩

namespace Controlled
variable {D : Line b} {A : Gate b} (h : D.Controlled A)

include h

theorem split_any (g x : B) (hx : A.m < (A.p x - A.p g).natAbs) :
    D.L g + D.L x - 2*|A.p g| - 3*A.m ≤ D.L (g⁻¹ * x) := by
  have he := h.split (b ^ (-A.p g) * g) (b ^ (-A.p g) * x)
    (by rw [A.shift]; omega) (by rw [A.shift, neg_add_eq_sub]; exact hx)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
  have hl := (h.linear g (-A.p g)).1
  have hr := (h.linear x (-A.p g)).1
  simp only [Int.abs_eq_natAbs] at hl hr ⊢; omega

theorem gradient (x : B) : |A.p x| ≤ D.L x + A.m := by
  have hu := (h.linear x (-A.p x)).2
  rw [neg_add_cancel, abs_zero] at hu
  have := D.nn (b ^ (-A.p x) * x); omega

theorem step_bound (n : ℕ) (hn : 10 * (A.m : ℤ) < n) (u v : B)
    (min : ∀ k : ℤ, (n : ℤ) ∣ k → D.L (u⁻¹ * v) ≤ D.L (u⁻¹ * (b ^ k * v))) :
    2 * |A.p v - A.p u| ≤ (n : ℤ) + 6 * A.m := by
  by_contra! bad
  let k : ℤ := if A.p v < A.p u then n else -(n : ℤ)
  have hd : (n : ℤ) ∣ k := by unfold k; split <;> simp
  let u' := b ^ (-A.p u) * u
  let v' := b ^ (-A.p u) * v
  have hu : A.p u' = 0 := by unfold u'; rw [A.shift]; omega
  have hv : A.p v' = A.p v - A.p u := by unfold v'; rw [A.shift]; omega
  have hb := h.split u' v' hu (by rw [hv]; rw [Int.abs_eq_natAbs] at bad; omega)
  have hm : D.L (u'⁻¹ * v') ≤ D.L (u'⁻¹ * (b ^ k * v')) := by
    have he : b ^ k * v' = b ^ (-A.p u) * (b ^ k * v) := by
      unfold v'; rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm k]
    rw [he]; simpa [u', v', mul_assoc] using min k hd
  have h1 := D.tri u'⁻¹ (b ^ k * v')
  rw [D.inv] at h1
  have h2 := (h.linear v' k).2
  rw [hv] at h2
  have h3 : |A.p v - A.p u| ≤ |k + (A.p v - A.p u)| + 2*A.m := by omega
  unfold k at h3
  split at h3 <;> simp only [Int.abs_eq_natAbs] at bad h3 <;> omega

theorem turn (a w : B) (k : ℤ) (ha : ¬ ∃ j : ℤ, a = b ^ j)
    (h1 : A.p a = 0) (h2 : A.p a⁻¹ = 0)
    (hp : 3 * (A.m : ℤ) < |A.p w|) (hq : 3 * (A.m : ℤ) < |k + A.p w|) :
    D.L a + |A.p w| + |k + A.p w| - 8 * A.m ≤ D.L (w⁻¹ * (a * (b ^ k * w))) := by
  let u := b ^ k * w
  let v := a * u
  have hu : A.p u = k + A.p w := A.shift k w
  have hu' : A.m < (A.p u - A.p a⁻¹).natAbs := by
    rw [hu, h2, sub_zero]; rw [Int.abs_eq_natAbs] at hq; omega
  have hi : ¬ ∃ l : ℤ, a⁻¹ = b ^ l := by
    rintro ⟨l, he⟩; exact ha ⟨-l, by rw [zpow_neg, ← he, inv_inv]⟩
  have hv : (A.p v).natAbs ≤ A.m := by
    have := A.separate _ hi u hu'
    rwa [inv_inv, h1, sub_zero] at this
  have he := h.split a⁻¹ u h2 (by simpa [h2] using hu')
  rw [inv_inv, D.inv] at he
  have ht := h.split_any v w (by rw [Int.abs_eq_natAbs] at hp; omega)
  rw [← D.inv (v⁻¹ * w), mul_inv_rev, inv_inv] at ht
  have hw := h.gradient w
  have hr := h.gradient u
  rw [hu] at hr
  change D.L a + D.L u - A.m ≤ D.L v at he
  change _ ≤ D.L (w⁻¹ * v)
  rw [Int.abs_eq_natAbs (A.p v)] at ht; omega

end Controlled

variable {H : Type} [Group H]

def Shortest (q : B →* H) (x : B) := ∀ u v : B,
  q v = q (u * x * u⁻¹) → D.L x ≤ D.L v

theorem exists_shortest (q : B →* H) (x : B) :
    ∃ y, D.Shortest q y ∧ ∃ u, q y = q (u * x * u⁻¹) := by
  let P (j : ℤ) := ∃ y u, q y = q (u * x * u⁻¹) ∧ D.L y = j
  have hp : ∃ j, P j := ⟨_, x, 1, by simp, rfl⟩
  obtain ⟨_, ⟨y, u, h, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, by rintro _ ⟨y, u, _, rfl⟩; exact D.nn _⟩ hp
  refine ⟨y, ?_, u, h⟩
  intro g v hv
  apply hmin
  refine ⟨v, g*u, ?_, rfl⟩
  rw [hv, map_mul, map_mul, h]; simp [mul_assoc]

theorem kills {q : B →* H} {n : ℕ} (hq : q (b ^ n) = 1) {k : ℤ} (hk : (n : ℤ) ∣ k) :
    q (b ^ k) = 1 := by
  obtain ⟨l, rfl⟩ := hk
  rw [zpow_mul, zpow_natCast, map_zpow, hq, one_zpow]

theorem centered {q : B →* H} {n : ℕ} (hq : q (b ^ n) = 1) (hn : 0 < n) (k : ℤ) :
    ∃ j : ℤ, 2*|j| ≤ n ∧ q (b ^ j) = q (b ^ k) := by
  have h1 := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
  have h3 : (n : ℤ) ∣ k - k % n := by
    refine ⟨k / n, ?_⟩; have := Int.emod_add_mul_ediv k n; omega
  have eq : q (b ^ (k % n)) = q (b ^ k) := by
    have := kills hq h3
    rw [zpow_sub, map_mul, map_inv, mul_inv_eq_one] at this
    exact this.symm
  by_cases hs : 2*(k % n) ≤ (n : ℤ)
  · exact ⟨k % n, by rw [abs_of_nonneg h1]; omega, eq⟩
  · refine ⟨k % n - n, by rw [abs_of_neg (by omega)]; omega, ?_⟩
    rw [zpow_sub, zpow_natCast, map_mul, map_inv, hq, inv_one, mul_one, eq]

theorem spread (N M k : ℤ) (hM : 0 < M) (f : ℕ → ℤ)
    (step : ∀ j, 2 * |f (j + 1) - f j| ≤ N + 6 * M)
    (band : ∀ j, |f j| ≤ 3 * M ∨ |k + f j| ≤ 3 * M ∨ 2 * (|f j| + |k + f j|) ≤ N + 18 * M)
    (j : ℕ) : 2 * |f j - f 0| ≤ N + 50*M := by
  simp only [Int.abs_eq_natAbs] at step band ⊢
  have hn := step 0
  by_cases hk : 2 * k.natAbs ≤ N + 30*M
  · have := band 0; have := band j; omega
  · have hl (t : ℕ) : (f t).natAbs ≤ 3*M ∨ (k+f t).natAbs ≤ 3*M := by
      have := band t; omega
    have h : ∀ t : ℕ, (f t).natAbs ≤ 3*M ↔ (f 0).natAbs ≤ 3*M := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have := step t; have := hl t; have := hl (t+1); omega
    have := h j; have := hl j; have := hl 0; omega

namespace Controlled
variable {D : Line b} {A : Gate b} (h : D.Controlled A)
include h

theorem orbit {q : B →* H} {n : ℕ} (hq : q (b ^ n) = 1) (hn : 10 * (A.m : ℤ) < n)
    (x : B) (hx : D.Shortest q x) (g : B) (hg : ¬ ∃ j : ℤ, g * x * g⁻¹ = b ^ j) (i : ℕ) :
    2 * |A.p (g * x ^ i) - A.p g| ≤ (n : ℤ) + 50 * A.m := by
  let y := g * x * g⁻¹
  let u := b ^ (-A.p y) * g
  let a := b ^ (-A.p y) * y * b ^ A.p y⁻¹
  let k := A.p y - A.p y⁻¹
  let w (j : ℕ) := u * x ^ j
  have hp := A.pos
  have ha : ¬ ∃ j : ℤ, a = b ^ j := outside hg _ _
  have he : A.p a = 0 := by
    unfold a; rw [A.right _ (by simpa using outside hg (-A.p y) 0), A.shift]; omega
  have he' : A.p a⁻¹ = 0 := by
    have hv : ¬ ∃ l : ℤ, y⁻¹ = b ^ l := by
      rintro ⟨l, hl⟩; exact hg ⟨-l, by change y = _; rw [zpow_neg, ← hl, inv_inv]⟩
    unfold a
    rw [mul_inv_rev, mul_inv_rev (b ^ (-A.p y)) y, ← zpow_neg, ← zpow_neg,
      A.shift, A.right _ hv]; omega
  have hc : a * b ^ k = u * x * u⁻¹ := by
    unfold a k u y
    rw [mul_assoc _ (b ^ _), ← zpow_add, add_sub_cancel, mul_inv_rev, zpow_neg, inv_inv]
    simp [mul_assoc]
  obtain ⟨l, hl, hl'⟩ := centered hq (by omega) k
  have hupper := hx u (a * b ^ l) (by rw [← hc, map_mul, hl', ← map_mul])
  have hbound : 2*D.L x ≤ 2*D.L a + n + 2*A.m := by
    have := D.tri a (b ^ l); have := D.hi l; have := h.bound; omega
  have next (j : ℕ) : w (j+1) = w j * x := by simp [w, pow_succ, mul_assoc]
  have ht (j : ℕ) : a * (b ^ k * w j) = w j * x := by
    rw [← mul_assoc, hc]; simp [w, mul_assoc, ← pow_succ', ← pow_succ]
  have hd := spread (n : ℤ) A.m k (by omega) (fun j => A.p (w j)) (by
    intro j
    rw [next]
    apply h.step_bound n hn
    intro r hr
    rw [inv_mul_cancel_left]
    apply hx 1
    simp [kills hq hr]) (by
    intro j
    by_cases hl : |A.p (w j)| ≤ 3 * (A.m : ℤ)
    · exact Or.inl hl
    by_cases hr : |k + A.p (w j)| ≤ 3 * (A.m : ℤ)
    · exact Or.inr (Or.inl hr)
    have lo := h.turn a (w j) k ha he he' (lt_of_not_ge hl) (lt_of_not_ge hr)
    rw [ht, inv_mul_cancel_left] at lo
    exact Or.inr (Or.inr (by omega))) i
  simpa only [w, u, mul_assoc, pow_zero, mul_one, A.shift, add_sub_add_left_eq_sub] using hd

end Controlled
end Line
end

def near (r x y : G) : Prop := ∃ g e, y = slide r g e * x

theorem near_symm {r x y : G} (h : near r x y) : near r y x := by
  obtain ⟨g, e, rfl⟩ := h
  exact ⟨g, !e, by rw [slide_inv, inv_mul_cancel_left]⟩

theorem near_translate {r x y : G} (h : near r x y) (a : G) : near r (a*x) (a*y) := by
  obtain ⟨g, e, rfl⟩ := h
  exact ⟨a * g, e, by simp [slide_conj, mul_assoc]⟩

theorem slide_agree (p : G →* B) (central : ∀ g, p g = 1 → ∀ t, Commute g t)
    (a r g h : G) (e : Bool) (hcomm : Commute a r) (he : ∃ k : ℤ, p g = p h * p a ^ k) :
    slide r g e = slide r h e := by
  obtain ⟨k, hk⟩ := he
  let t := (h * a ^ k)⁻¹ * g
  have ht : p t = 1 := by simp [t, hk]
  let y := if e then r else r⁻¹
  have hy : Commute a y := by
    unfold y
    split
    · exact hcomm
    · exact hcomm.inv_right
  have hh : Commute (a ^ k * t) y := (hy.zpow_left k).mul_left (central t ht y)
  change g * y * g⁻¹ = h * y * h⁻¹
  have hg : g = h * (a ^ k * t) := by simp [t, ← mul_assoc]
  rw [hg, mul_inv_rev, mul_assoc h _ y, hh.eq]
  simp [mul_assoc]

def liftHeight (p : G →* B) (central : ∀ g, p g = 1 → ∀ t, Commute g t)
    (a c r : G) (hc : p c = 1) (n : ℕ) (hr : p r = p a ^ n) (hcomm : Commute a r)
    (D : Height (p a) n) (S : Set G) (hs : ∀ s ∈ S, ∃ g, s = g * r * g⁻¹) : Peak c S where
  edge := near r
  ht := fun x => D.d (p x)
  zero := by intro k; simp [hc, D.origin]
  adjacent := by
    intro s h g x
    obtain ⟨t, rfl⟩ := hs s h
    exact ⟨g * t, true, by simp [slide, mul_assoc]⟩
  symm := near_symm
  strict := by
    rintro x _ ⟨g, e, rfl⟩
    rw [map_mul, slide_map, hr]
    exact D.moves _ _ _
  peak := by
    rintro x _ _ ⟨g, e, rfl⟩ ⟨h, f, rfl⟩ hy hz
    simp only [map_mul, slide_map, hr] at hy hz
    rcases D.fork _ _ _ _ _ hy hz with ⟨rfl, hh⟩ | h1 | h2
    · left; rw [slide_agree p central a r g h e hcomm hh]
    · refine Or.inr ⟨slide r g e * (slide r h f * x),
        near_translate ⟨h, f, rfl⟩ _, near_symm ⟨g, e, rfl⟩, ?_⟩
      simpa only [map_mul, slide_map, hr] using h1
    · refine Or.inr ⟨slide r h f * (slide r g e * x),
        ⟨h, f, rfl⟩, near_symm (near_translate ⟨g, e, rfl⟩ _), ?_⟩
      simpa only [map_mul, slide_map, hr] using h2

namespace Axes
variable {b : B} (A : Axes b)

def Invariant : Prop := ∀ a g x : B,
    A.p (a*g) (a*x) - A.p (a*g) a = A.p g x - A.p g 1

def Short (n : ℕ) (x : B) : Prop := ∀ g, |A.p g x - A.p g 1| ≤ (n : ℤ) - 3 * A.c

theorem remains_short (hi : A.Invariant) (n : ℕ) (hn : 30 * A.c < n) (g x : B) (k : ℤ)
    (hk : |k| = (n : ℤ)) (hx : A.Short n x)
    (dec : |A.p g x - A.p g 1 + k| < |A.p g x - A.p g 1|) :
    A.Short n (g * b ^ k * g⁻¹ * x) := by
  let r := g * b ^ k * g⁻¹
  have hp : A.p g (r * x) = A.p g x + k := A.shift _ _ _
  have hr : A.p g r = A.p g 1 + k := by simpa using A.shift g 1 k
  have hc := A.hc
  have hs := hx g
  have h1 : 2*A.c < |A.p g x - A.p g 1| := by
    simp only [Int.abs_eq_natAbs] at hk dec ⊢; omega
  have h2 : 2*A.c < |A.p g (r*x) - A.p g 1| := by
    simp only [Int.abs_eq_natAbs] at hk hs ⊢; omega
  intro h
  change |A.p h (r*x) - A.p h 1| ≤ _
  by_cases he : ∃ t : ℤ, g = h * b ^ t
  · rw [← A.same g h he]
    rw [hp, add_sub_right_comm]; omega
  by_contra! bad
  rcases A.ordered g h (r*x) he h2 (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e3 : A.p h r = A.foot h g := by
      apply A.shadow g h he r
      rw [← e1, hr, hp, add_sub_add_right_eq_sub, abs_sub_comm]; omega
    have hh := hi r (r⁻¹*h) x
    rw [mul_inv_cancel_left, e3, ← e2] at hh
    have hs' := hx (r⁻¹*h)
    rw [hh] at bad; omega
  · have e3 : A.p h x = A.foot h g := A.shadow g h he x (by rw [← e2]; omega)
    rw [e1, ← e3] at bad
    exact (not_lt_of_ge (hx h)) bad

/-- A kernel element has a turn of size at least `n - O(1)`, not just `n/2`.
Otherwise every descending move preserves the upper bound and leaves a nonzero turn. -/
theorem short_kernel (hi : A.Invariant) (n : ℕ) (hn : 30 * A.c < n) (ho : Odd n)
    {x : B} (hx : x ∈ Subgroup.normalClosure {b ^ n}) (hs : A.Short n x) : x = 1 := by
  let d : Peak (1 : B) {b ^ n} := liftHeight (MonoidHom.id B)
    (fun g h t => by change g = 1 at h; rw [h]; exact Commute.one_left t)
    b 1 (b ^ n) rfl n rfl ((Commute.refl _).pow_right n) (A.height n hn ho) _
    (by rintro s hs; exact ⟨1, by simpa using (show s = b ^ n from hs)⟩)
  have hd := d.down_of_mem hx
  clear hx
  induction hd with
  | root => rfl
  | @cons x y he hlt _ ih =>
    change near (b ^ n) x y at he
    obtain ⟨g, e, rfl⟩ := he
    change A.len (slide (b ^ n) g e * x) < A.len x at hlt
    have dec := ((A.compare g x n e hn ho).resolve_right hlt.not_gt).2
    have hk : |jump n e| = (n : ℤ) := by cases e <;> simp [jump]
    rw [slide_eq] at ih
    have h := congrArg (A.p g) (ih (A.remains_short hi n hn g x _ hk hs dec))
    rw [A.shift] at h
    have hh := hs g
    have := A.hc
    simp only [Int.abs_eq_natAbs] at hh hk; omega

end Axes

namespace CoarseFrame
variable {b : B} (A : CoarseFrame b) (D : A.P.Rigid)

theorem invariant : (A.strong D).axes.Invariant := by
  intro a g x
  obtain ⟨e, σ, hp, ht, hv, hs⟩ := A.translate a
  change D.p (A.v (A.idx (a*g))) (A.pt (a*x)) - D.p (A.v (A.idx (a*g))) (A.pt a) =
    D.p (A.v (A.idx g)) (A.pt x) - D.p (A.v (A.idx g)) (A.pt 1)
  have h1 := D.cov e hp _ _ (A.disj x (A.idx g))
  have h2 := D.cov e hp _ _ (A.disj 1 (A.idx g))
  have h3 := hp _ _ _ (A.disj 1 (A.idx g)) (A.disj x (A.idx g))
  simp only [ht, hv, hs, mul_one] at h1 h2 h3
  omega

end CoarseFrame

namespace Line
variable {b : B}

theorem short_if_angles {A : Gate b} (D : A.frame.P.Rigid) {n : ℕ}
    (hn : 3000 * A.m < n) (x : B)
    (angles : ∀ t, 2 * |A.p (t * x) - A.p t| ≤ (n : ℤ) + n / 4 + 600 * A.m) :
    (A.frame.strong D).axes.Short n x := by
  intro g
  let t := (A.line g).val⁻¹
  have he := angles t
  let v := A.frame.v (A.frame.idx g)
  have delta (y : B) : ((A.frame.strong D).axes.p g y - A.p (t * y)).natAbs ≤ 4 * A.m :=
    D.close v (A.frame.pt y) (A.frame.disj y _)
  have h1 := delta 1
  rw [mul_one] at h1
  have h2 := delta x
  have hc : (A.frame.strong D).axes.c = 4 * (22 * (A.m : ℤ)) := rfl
  rw [hc]
  simp only [Int.abs_eq_natAbs] at he ⊢; omega

theorem short_powers {L : Line b} {A : Gate b} (h : L.Controlled A)
    (D : A.frame.P.Rigid) {H : Type} [Group H] {q : B →* H} {n : ℕ}
    (hq : q (b ^ n) = 1) (hn : 3000 * A.m < n) (x : B) (hx : L.Shortest q x)
    (hnc : ∀ g : B, ¬ ∃ j : ℤ, g * x * g⁻¹ = b ^ j) (i : ℕ) :
    (A.frame.strong D).axes.Short n (x ^ i) := by
  apply short_if_angles D hn
  intro t; have := h.orbit hq (by omega) x hx t (hnc t) i; omega

/-- No new finite-order elements other than powers of the filled period, up to conjugacy. -/
theorem torsion_lifts (L : Line b) : ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n →
    ∀ {H : Type} [Group H] (q : B →* H), q.ker = Subgroup.normalClosure {b ^ n} →
    ∀ x, IsOfFinOrder (q x) → ∃ y, IsConj (q x) (q y) ∧
      (IsOfFinOrder y ∨ ∃ j : ℤ, y = b ^ j) := by
  obtain ⟨A, h⟩ := L.controlled
  obtain ⟨D⟩ := A.frame.P.admits
  refine ⟨3000 * A.m, ?_⟩
  intro n hn ho H inst q hker x hx
  have hq : q (b ^ n) = 1 := MonoidHom.mem_ker.mp (by
    rw [hker]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  obtain ⟨y, hy, u, hu⟩ := L.exists_shortest q x
  have conj : IsConj (q x) (q y) := isConj_iff.mpr ⟨q u, by simp [hu]⟩
  by_cases hc : ∃ g : B, ∃ j : ℤ, g * y * g⁻¹ = b ^ j
  · obtain ⟨g, j, hj⟩ := hc
    exact ⟨_, conj.trans (isConj_iff.mpr ⟨q g, by rw [← hj]; simp⟩), Or.inr ⟨j, rfl⟩⟩
  refine ⟨y, conj, Or.inl ?_⟩
  obtain ⟨i, hi, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hmem : y ^ i ∈ Subgroup.normalClosure {b ^ n} := by
    rw [← hker, MonoidHom.mem_ker, map_pow, hu, map_mul, map_mul, map_inv, conj_pow, he]
    simp
  have hd := short_powers h D hq hn y hy (not_exists.mp hc) i
  have hb : (A.frame.strong D).axes.c = 4 * (22 * (A.m : ℤ)) := rfl
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨i, hi,
    Axes.short_kernel _ (A.frame.invariant D) n (by rw [hb]; omega) ho hmem hd⟩

end Line

namespace Gate
variable {b : B} (A : Gate b)

theorem backwards {g : B} (h : ¬ ∃ j : ℤ, g = b ^ j) : ¬ ∃ j : ℤ, g⁻¹ = b ^ j := by
  rintro ⟨j, hj⟩
  exact h ⟨-j, by rw [zpow_neg, ← hj, inv_inv]⟩

theorem branch {T : B} (hT : ¬ ∃ j : ℤ, T = b ^ j) (x : B) :
    (A.p (T*x) - A.p T).natAbs ≤ A.m ∨ (A.p x - A.p T⁻¹).natAbs ≤ A.m := by
  by_cases h : (A.p (T*x) - A.p T).natAbs ≤ A.m
  · exact .inl h
  · exact .inr (by simpa using A.separate _ hT (T*x) (lt_of_not_ge h))

theorem runaway {T : B} (hT : ¬ ∃ j : ℤ, T = b ^ j)
    (h : 2 * A.m < (A.p T - A.p T⁻¹).natAbs) (j : ℕ) (hj : 0 < j) :
    (A.p (T^j) - A.p T).natAbs ≤ A.m := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have := ih (by omega)
      rw [pow_succ']
      exact (A.branch hT _).resolve_right (by omega)

theorem finite_turn {T : B} (hT : ¬ ∃ j : ℤ, T = b ^ j) (hf : IsOfFinOrder T) :
    (A.p T - A.p T⁻¹).natAbs ≤ 2*A.m := by
  obtain ⟨j,hj,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  by_contra! h
  have h1 := A.runaway hT h j hj
  have h2 := A.runaway (backwards hT) (by rw [inv_inv]; omega) j hj
  rw [he] at h1
  rw [inv_pow, he, inv_one] at h2
  omega

theorem conjugate_far (u : B) (hu : ¬ ∃ i : ℤ, u = b ^ i) (l : ℤ) (hl : A.m < l.natAbs) :
    (A.p (u * b ^ l * u⁻¹) - A.p u).natAbs ≤ A.m := by
  by_contra! h
  have hv : ¬ ∃ i : ℤ, u * b ^ l = b ^ i := by simpa using Line.outside hu 0 l
  rw [← A.right u hu l] at h
  have hp := A.separate _ hv _ h
  rw [inv_mul_cancel_left, mul_inv_rev, ← zpow_neg, A.shift] at hp
  omega

theorem conjugate_turn (L : Line b) (u : B) (hu : ¬ ∃ i : ℤ, u = b ^ i) (l : ℤ) (hl : l ≠ 0) :
    (A.p (u * b ^ l * u⁻¹) - A.p u).natAbs ≤ 3 * A.m := by
  let T := u * b ^ l * u⁻¹
  have ht : ¬ ∃ j : ℤ, T = b ^ j := by
    rintro ⟨j, hj⟩
    have e := L.mal _ (backwards hu) l (-j) (by
      rw [zpow_neg, ← hj]; simp [T, mul_assoc])
    contradiction
  have hfar (r : ℤ) (hr : r ≠ 0) : A.m < (r * ((A.m+1 : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := Nat.le_mul_of_pos_left (A.m+1) (Int.natAbs_pos.mpr hr); omega
  have far (r : ℤ) (hr : r ≠ 0) :
      (A.p ((u * b ^ r * u⁻¹) ^ (A.m+1)) - A.p u).natAbs ≤ A.m := by
    rw [conj_pow, ← zpow_natCast (b ^ r), ← zpow_mul]
    exact A.conjugate_far u hu _ (hfar r hr)
  by_cases h : 2*A.m < (A.p T - A.p T⁻¹).natAbs
  · have h1 := A.runaway ht h (A.m+1) (by omega)
    have h2 : (A.p (T ^ (A.m+1)) - A.p u).natAbs ≤ A.m := far l hl
    change (A.p T - A.p u).natAbs ≤ _; omega
  · have h1 := A.branch ht u
    have h2 : A.p (T * u) = A.p u := by simp [T, A.right _ hu l]
    rw [h2] at h1
    change (A.p T - A.p u).natAbs ≤ _
    omega

end Gate

namespace Line
variable {b : B} {L : Line b} {A : Gate b} {H : Type} [Group H] {q : B →* H} {n : ℕ}

theorem no_finite_pow (D : Line b) {i : ℤ} (h : IsOfFinOrder (b ^ i)) : i = 0 := by
  obtain ⟨P, _⟩ := D.controlled
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have eq := P.shift (i * m) 1
  rw [zpow_mul, zpow_natCast, he, one_mul] at eq
  exact (mul_eq_zero.mp (show i * (m : ℤ) = 0 by omega)).resolve_right (by omega)

theorem kernel_test (hn : 3000 * A.m < n) (ho : Odd n)
    (hk : q.ker = Subgroup.normalClosure {b ^ n}) {z : B} (hz : q z = 1)
    (ht : ∀ g, 2 * |A.p (g * z) - A.p g| ≤ (n : ℤ) + n / 4 + 600 * A.m) : z = 1 := by
  obtain ⟨D⟩ := A.frame.P.admits
  have hm : z ∈ Subgroup.normalClosure {b ^ n} := hk ▸ MonoidHom.mem_ker.mpr hz
  have hc : (A.frame.strong D).axes.c = 4 * (22 * (A.m : ℤ)) := rfl
  exact Axes.short_kernel _ (A.frame.invariant D) n (by rw [hc]; omega) ho hm
    (short_if_angles D hn z ht)

namespace Controlled
variable (h : L.Controlled A)
include h

theorem small_shift (u t : B) : (A.p (u*t) - A.p u).natAbs ≤ 3*(A.m : ℤ) + L.L t := by
  by_cases hg : A.m < (A.p (u*t) - A.p u).natAbs
  · have ht := h.split (b ^ (-A.p u) * u) (b ^ (-A.p u) * (u*t))
      (by rw [A.shift]; omega) (by rw [A.shift, neg_add_eq_sub]; exact hg)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left] at ht
    have hl := h.gradient (b ^ (-A.p u) * (u*t))
    rw [A.shift, neg_add_eq_sub, Int.abs_eq_natAbs] at hl
    have := L.nn (b ^ (-A.p u) * u); omega
  · have := L.nn t; omega

theorem shortest_step (hn : 3000 * A.m < n) (hq : q (b ^ n) = 1) (y : B)
    (hm : ∀ y', q y' = q y → L.L y ≤ L.L y') (g : B) :
    2 * |A.p (g*y) - A.p g| ≤ (n : ℤ) + 6 * A.m := by
  apply h.step_bound n (by omega)
  intro k hk
  rw [inv_mul_cancel_left]
  apply hm
  simp [kills hq hk]

theorem old_commutes (hn : 3000 * A.m < n) (ho : Odd n)
    (hk : q.ker = Subgroup.normalClosure {b ^ n}) (y t : B)
    (hm : ∀ y', q y' = q y → L.L y ≤ L.L y') (hf : IsOfFinOrder t)
    (hs : 50 * L.L t ≤ n) (hc : Commute (q y) (q t)) : Commute y t := by
  by_cases ht : t = 1
  · rw [ht]; exact Commute.one_right _
  have hq : q (b ^ n) = 1 := MonoidHom.mem_ker.mp (by
    rw [hk]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  have he : q (y*t*y⁻¹*t⁻¹) = 1 := by simp [hc.eq]
  have hw : y*t*y⁻¹*t⁻¹ = 1 := by
    apply kernel_test hn ho hk he
    intro g
    let u := g*y
    let T := u*t*u⁻¹
    have hT : IsOfFinOrder T := by
      obtain ⟨l, hl, he'⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨l, hl, by simp [T, conj_pow, he']⟩
    have hne : ¬∃ j : ℤ, T = b ^ j := by
      rintro ⟨j, hj⟩
      have hz := L.no_finite_pow (hj ▸ hT : IsOfFinOrder (b ^ j))
      rw [hz, zpow_zero] at hj
      apply ht
      simpa [T, mul_assoc] using congrArg (fun z => u⁻¹ * z * u) hj
    have hu : T * u = u * t := by simp [T]
    have hg : T * g = g * (y*t*y⁻¹) := by simp [T, u, mul_assoc]
    have h1 := A.branch hne u
    rw [hu] at h1
    have h2 := A.branch hne g
    have h3 := A.finite_turn hne hT
    have h4 := h.small_shift u t
    have h5 := h.small_shift (T*g) t⁻¹
    rw [L.inv] at h5
    have h6 : 2 * |A.p u - A.p g| ≤ (n : ℤ) + 6*A.m := h.shortest_step hn hq y hm g
    have h7 : 2 * |A.p (T*g) - A.p (u*t)| ≤ (n : ℤ) + 6*A.m := by
      have := h.shortest_step hn hq y hm (T*g)
      rw [mul_assoc, ← show u = g*y from rfl, hu, abs_sub_comm] at this
      exact this
    rw [← mul_assoc, ← hg, Int.abs_eq_natAbs]
    rw [Int.abs_eq_natAbs] at h6 h7
    -- The old letter is bounded independently of the exponent.
    have hm0 := A.pos
    omega
  exact (show y*t = t*y from by
    simpa [mul_assoc] using congrArg (fun z => z*t*y) hw)

set_option maxHeartbeats 800000 in
-- The commutator estimate requires several large integer arithmetic goals.
theorem new_commutes (hn : 3000 * A.m < n) (ho : Odd n)
    (hk : q.ker = Subgroup.normalClosure {b ^ n}) (y : B) (l : ℤ) (hl : 2 * |l| ≤ n)
    (hl0 : l ≠ 0) (hm : ∀ y', q y' = q y → L.L y ≤ L.L y')
    (hy : |A.p y| ≤ A.m) (hc : Commute (q y) (q (b ^ l))) : ∃ j : ℤ, y = b ^ j := by
  by_contra hne
  have hq : q (b ^ n) = 1 := MonoidHom.mem_ker.mp (by
    rw [hk]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  have he : q (y*b^l*y⁻¹*(b^l)⁻¹) = 1 := by
    simp only [map_mul, map_inv, hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  have hw : y*b^l*y⁻¹*(b^l)⁻¹ = 1 := by
    apply kernel_test hn ho hk he
    intro g
    let u := g*y
    let T := u*b^l*u⁻¹
    have hg : T * g = g * (y*b^l*y⁻¹) := by simp [T, u, mul_assoc]
    have hu : T * u = u * b^l := by simp [T]
    rw [← mul_assoc, ← hg, ← zpow_neg, Int.abs_eq_natAbs]
    by_cases hpow : ∃ j : ℤ, u = b^j
    · obtain ⟨j, hj⟩ := hpow
      have hT : T = b^l := by
        unfold T; rw [hj, ← zpow_add, ← zpow_neg, ← zpow_add, add_right_comm]; simp
      have he' : ¬ ∃ k : ℤ, b^l * g = b^k := by
        rintro ⟨k, hk⟩
        have e : g = b^(-l+k) := by rw [zpow_add, ← hk, zpow_neg, inv_mul_cancel_left]
        exact hne ⟨-(-l+k)+j, by rw [zpow_add, zpow_neg, ← e, ← hj]; simp [u]⟩
      rw [hT, A.right _ he', A.shift]; rw [Int.abs_eq_natAbs] at hl; omega
    have hT : ¬ ∃ j : ℤ, T = b^j := by
      rintro ⟨j, hj⟩
      exact hl0 (L.mal _ (Gate.backwards hpow) l (-j) (by
        rw [zpow_neg, ← hj]; simp [T, mul_assoc]))
    have h1 : (A.p T - A.p u).natAbs ≤ 3*A.m := A.conjugate_turn L u hpow l hl0
    have h2 : (A.p T⁻¹ - A.p u).natAbs ≤ 3*A.m := by
      simpa [T, mul_assoc] using A.conjugate_turn L u hpow (-l) (neg_ne_zero.mpr hl0)
    have h3 := A.branch hT g
    have h4 : 2 * |A.p u - A.p g| ≤ (n : ℤ) + 6*A.m := h.shortest_step hn hq y hm g
    have h5 : 2 * |A.p u - A.p (T*g)| ≤ (n : ℤ) + 6*A.m := by
      have := h.shortest_step hn hq y hm (T*g)
      rw [mul_assoc, ← show u = g*y from rfl, hu, A.right _ hpow] at this
      exact this
    rw [Int.abs_eq_natAbs] at h4 h5 hy hl
    by_cases hw : ∃ j : ℤ, T*g = b ^ j
    · obtain ⟨j, hj⟩ := hw
      have hp : A.p g = A.p T⁻¹ := by
        rw [← A.right _ (Gate.backwards hT) j, ← hj, inv_mul_cancel_left]
      have hu' : b ^ j * y = u * b ^ l := by rw [← hj, mul_assoc]; exact hu
      have hz := congrArg A.p hu'
      rw [A.shift, A.right _ hpow] at hz
      have hc0 := h.gradient 1
      have hc1 := L.hi 0
      rw [zpow_zero, abs_zero] at hc1
      rw [Int.abs_eq_natAbs] at hc0
      have := h.bound
      rw [hj, ← zpow_add, ← mul_one (b ^ (j + -l)), A.shift]
      clear h3 h4 h5 h1
      omega
    · rw [A.right _ hw]; omega
  have hz := L.mal y hne (-l) l (by
    have hxy : y*b^l = b^l*y := by simpa [mul_assoc] using congrArg (fun z => z*b^l*y) hw
    rw [zpow_neg, mul_assoc, hxy, inv_mul_cancel_left])
  exact hl0 (neg_eq_zero.mp hz)

theorem new_centralizer (hn : 3000 * A.m < n) (ho : Odd n)
    (hk : q.ker = Subgroup.normalClosure {b ^ n}) (hs : Function.Surjective q)
    (l : ℤ) (hl : q (b ^ l) ≠ 1) (y : H) (hc : Commute y (q (b ^ l))) :
    ∃ k : ℤ, y = q b ^ k := by
  have hq : q (b ^ n) = 1 := MonoidHom.mem_ker.mp (by
    rw [hk]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  let P (i : ℤ) := ∃ v : B, ∃ j : ℤ, q v = q (b ^ j) * y ∧ L.L v = i
  obtain ⟨u, hu⟩ := hs y
  have he : ∃ i, P i := ⟨_, u, 0, by simp [hu], rfl⟩
  obtain ⟨_, ⟨v, j, hv, rfl⟩, hm⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, by rintro _ ⟨v, j, _, rfl⟩; exact L.nn _⟩ he
  have hp : |A.p v| ≤ A.m := by
    have h1 := (h.linear v (-A.p v)).2
    rw [neg_add_cancel, abs_zero] at h1
    have h2 := hm _ ⟨b ^ (-A.p v) * v, -A.p v + j, by rw [map_mul, hv, zpow_add, map_mul,
      mul_assoc], rfl⟩
    omega
  obtain ⟨r, hr, heq⟩ := centered hq (by omega) l
  have h0 : r ≠ 0 := by rintro rfl; apply hl; rw [← heq]; simp
  have hcm : Commute (q v) (q (b ^ r)) := by
    rw [heq, hv]
    apply Commute.mul_left _ hc
    rw [map_zpow, map_zpow]
    exact (Commute.refl _).zpow_zpow _ _
  obtain ⟨k, hk'⟩ := h.new_commutes hn ho hk v r hr h0
    (fun w hw => hm _ ⟨w, j, hw.trans hv, rfl⟩) hp hcm
  rw [hk', map_zpow, map_zpow] at hv
  exact ⟨-j+k, by rw [zpow_add, zpow_neg, hv, inv_mul_cancel_left]⟩

end Controlled
end Line

/-- Representatives of non-trivial torsion, with odd order and no infinite-order
centralizer elements. -/
def Regular (x : B) : Prop := (∃ n : ℕ, Odd n ∧ x ^ n = 1) ∧
  ∀ y, Commute y x → IsOfFinOrder y

def Tame (B : Type) [Group B] : Prop := ∃ S : Set B, S.Finite ∧ (∀ x ∈ S, Regular x) ∧
    ∀ t : B, IsOfFinOrder t → t ≠ 1 → ∃ x ∈ S, IsConj t x

theorem odd_pos {n : ℕ} (h : Odd n) : 0 < n := by obtain ⟨k,hk⟩ := h; omega

namespace Line
variable {b : B} {H : Type} [Group H] {q : B →* H} {n : ℕ}

theorem tame_quotient (L : Line b) (ht : Tame B) : ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n →
    ∀ {H : Type} [Group H] (q : B →* H), Function.Surjective q →
    q.ker = Subgroup.normalClosure {b ^ n} → Tame H := by
  obtain ⟨S, hf, hr, hclass⟩ := ht
  obtain ⟨m, hm⟩ := L.torsion_lifts
  obtain ⟨A, c⟩ := L.controlled
  obtain ⟨r, hsup⟩ := (hf.image L.L).bddAbove
  refine ⟨max m (max (3000 * A.m) (50*r).toNat), ?_⟩
  intro n hn ho H inst q hs hk
  have hc : 3000 * A.m < n := by omega
  have hq : q (b ^ n) = 1 := MonoidHom.mem_ker.mp (by
    rw [hk]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hb : IsOfFinOrder (q b) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, odd_pos ho, by rw [← map_pow, hq]⟩
  let T := {x : H | x ≠ 1 ∧ ∃ i : ℤ, x = q (b^i)}
  have hT : T.Finite := by
    apply ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).image (fun i => q (b^i))).subset
    rintro _ ⟨_, i, rfl⟩
    obtain ⟨j, hj, he⟩ := centered hq (odd_pos ho) i
    rw [Int.abs_eq_natAbs] at hj
    exact ⟨j, ⟨by omega, by omega⟩, he⟩
  refine ⟨q '' S ∪ T, (hf.image q).union hT, ?_, ?_⟩
  · rintro x (⟨t, ht, rfl⟩ | ⟨hx, j, rfl⟩)
    · obtain ⟨⟨l, hl, he⟩, hy⟩ := hr _ ht
      refine ⟨⟨l, hl, by rw [← map_pow, he, map_one]⟩, ?_⟩
      intro y hcy
      obtain ⟨v, hv⟩ := hs y
      let P (i : ℤ) := ∃ w : B, q w = y ∧ L.L w = i
      obtain ⟨_, ⟨w, hw, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P)
        ⟨0, by rintro _ ⟨w, _, rfl⟩; exact L.nn _⟩ ⟨_, v, hv, rfl⟩
      have bound : L.L t ≤ r := hsup ⟨t, ht, rfl⟩
      have co := c.old_commutes hc ho hk w t (fun z hz => hmin _ ⟨z, hz.trans hw, rfl⟩)
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨l, odd_pos hl, he⟩) (by omega) (by rwa [hw])
      obtain ⟨d, hd, he'⟩ := isOfFinOrder_iff_pow_eq_one.mp (hy w co)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, by rw [← hw, ← map_pow, he', map_one]⟩
    · refine ⟨⟨n, ho, ?_⟩, ?_⟩
      · rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast,
          ← map_pow, hq, one_zpow]
      · intro y hcy
        obtain ⟨k, rfl⟩ := c.new_centralizer hc ho hk hs j hx y hcy
        exact hb.zpow
  · intro t htf ht1
    obtain ⟨x, rfl⟩ := hs t
    obtain ⟨y, he, hy⟩ := hm n (by omega) ho q hk x htf
    have ne : q y ≠ 1 := by
      obtain ⟨z, hz⟩ := isConj_iff.mp he.symm
      intro h; apply ht1; rw [← hz, h]; simp
    rcases hy with hy | ⟨j,rfl⟩
    · obtain ⟨v, hv, hconj⟩ := hclass y hy (by rintro rfl; exact ne (map_one _))
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      exact ⟨q v, Or.inl ⟨v,hv,rfl⟩, he.trans (isConj_iff.mpr
        ⟨q g, by rw [← map_inv, ← map_mul, ← map_mul, hg]⟩)⟩
    · exact ⟨_, Or.inr ⟨ne, j, rfl⟩, he⟩

end Line
end Lifting

def N (R : Table) := Subgroup.normalClosure {v : F | ∃ b m, (b, m) ∈ R ∧ v = b ^ m}
instance instNormalN (R : Table) : (N R).Normal := by unfold N; infer_instance
abbrev Base (R : Table) := F ⧸ N R
def π (R : Table) : F →* Base R := QuotientGroup.mk' (N R)

def fill (R : Table) (a : F) (n : ℕ) : Table :=
  R ∪ {t | t.2 = n ∧ IsConj a t.1}

theorem power {R : Table} {a : F} {n : ℕ} (h : (a, n) ∈ R) :
    q R (u a) ^ n = q R z := by
  rw [← div_eq_one, ← map_pow, ← map_div, mem_iff]
  exact Subgroup.subset_normalClosure (s := rels R) ⟨a, n, h, rfl⟩

theorem projected (R : Table) :
    Subgroup.normalClosure {v : F | ∃ b m, (b, m) ∈ R ∧ v = b ^ m} =
      (K R).map (MonoidHom.fst F C) := by
  unfold K
  rw [Subgroup.map_normalClosure _ _ (fun x => ⟨(x, 1), rfl⟩)]
  congr 1
  ext y
  constructor
  · rintro ⟨b, m, h, rfl⟩
    exact ⟨_, ⟨b, m, h, rfl⟩, by simp [u, z]⟩
  · rintro ⟨_, ⟨b, m, h, rfl⟩, rfl⟩
    exact ⟨b, m, h, by simp [u, z]⟩

def project (R : Table) : E R →* Base R :=
  QuotientGroup.lift (K R) ((π R).comp (MonoidHom.fst F C)) (by
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := N R) x.1).mpr
    unfold N
    rw [projected]
    exact ⟨x, hx, rfl⟩)

theorem project_q (R : Table) (x : W) : project R (q R x) = π R x.1 := rfl

theorem project_central (R : Table) (g : E R) (hg : project R g = 1) (t : E R) : Commute g t := by
  obtain ⟨⟨a, c⟩, rfl⟩ := QuotientGroup.mk'_surjective (K R) g
  obtain ⟨⟨b, d⟩, rfl⟩ := QuotientGroup.mk'_surjective (K R) t
  have ha : a ∈ N R := (QuotientGroup.eq_one_iff a).mp hg
  unfold N at ha
  rw [projected] at ha
  obtain ⟨⟨v, e⟩, hv, he⟩ := ha
  change v = a at he
  subst v
  have eq : q R (a, c) = q R (1, c / e) := by
    rw [← div_eq_one, ← map_div, mem_iff]
    simpa using hv
  change q R (a, c) * q R (b, d) = q R (b, d) * q R (a, c)
  rw [eq, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp [mul_comm (c / e)]

theorem fill_step (R : Table) (a : F) (n : ℕ) (D : Height (π R a) n) : Step R (fill R a n) := by
  refine ⟨Set.subset_union_left, ⟨liftHeight (project R) (project_central R) (q R (u a)) (q R z)
    (q R (u a ^ n / z)) ?_ n ?_ ?_ D _ ?_⟩⟩
  · simp [project_q, z]
  · simp [project_q, u, z]
  · rw [map_div, map_pow, div_eq_mul_inv]
    exact (Commute.refl _ |>.pow_right n).mul_right
      (project_central R (q R z) (by simp [project_q, z]) _).symm.inv_right
  · rintro _ ⟨_, ⟨⟨b, m, hb, rfl⟩, ho⟩, rfl⟩
    rcases hb with hb | hb
    · exact (ho ⟨b, m, hb, rfl⟩).elim
    obtain ⟨hm, hc⟩ : m = n ∧ IsConj a b := hb
    subst m
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    refine ⟨q R (u g), ?_⟩
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1
    ext <;> simp [u, z, conj_pow]

theorem step_self (R : Table) : Step R R := by
  refine ⟨Set.Subset.rfl, ⟨⟨fun _ _ => False, fun _ => 0, fun _ => rfl, ?_,
    fun h => h.elim, fun h => h.elim, fun h => h.elim⟩⟩⟩
  rintro _ ⟨_, ⟨h, hn⟩, _⟩
  exact (hn h).elim

/-- Geometric part of the construction, stated with no central generator or charge.
The exponent is allowed to depend on the group, the word and the requested bound. -/
def LineFilling : Prop := ∃ P : Table → Prop, P seed ∧
    ∀ R, P R → Valid R → ∀ w, Handles R w ∨ ∃ a,
      (∃ j : ℤ, π R w = π R a ^ j) ∧ Nonempty (Line (π R a)) ∧
      ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 3 ∣ n ∧ Odd n ∧ P (fill R a n)

theorem pi_surj (R : Table) : Function.Surjective (π R) := QuotientGroup.mk'_surjective _

theorem fill_quotient (R : Table) (a : F) (n : ℕ) :
    ∃ f : Base R →* Base (fill R a n), Function.Surjective f ∧
      f.ker = Subgroup.normalClosure {π R a ^ n} ∧ ∀ x, f (π R x) = π (fill R a n) x := by
  let T := fill R a n
  have sub : N R ≤ N T := by
    apply Subgroup.normalClosure_mono
    rintro _ ⟨b, m, hb, rfl⟩
    exact ⟨b, m, Or.inl hb, rfl⟩
  let f := QuotientGroup.lift (N R) (π T) (by
    intro x hx
    exact (QuotientGroup.eq_one_iff x).mpr (sub hx))
  have hf (x : F) : f (π R x) = π T x := rfl
  refine ⟨f, ?_, le_antisymm ?_ ?_, hf⟩
  · intro y
    obtain ⟨x, rfl⟩ := pi_surj T y
    exact ⟨π R x, hf x⟩
  · have hs : N T ≤ (Subgroup.normalClosure {π R a ^ n}).comap (π R) := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨b, m, hb, rfl⟩
      change π R (b ^ m) ∈ Subgroup.normalClosure {π R a ^ n}
      rcases hb with h | h
      · have ht : b ^ m ∈ N R := Subgroup.subset_normalClosure ⟨b, m, h, rfl⟩
        have he : π R (b ^ m) = 1 := (QuotientGroup.eq_one_iff _).mpr ht
        rw [he]; exact Subgroup.one_mem _
      · obtain ⟨hm, hc⟩ : m = n ∧ IsConj a b := h
        obtain ⟨g, rfl⟩ := isConj_iff.mp hc
        rw [hm, conj_pow, map_mul, map_mul, map_inv, map_pow]
        exact Subgroup.normalClosure_normal.conj_mem _
          (Subgroup.subset_normalClosure (Set.mem_singleton _)) _
    intro x hx
    obtain ⟨w, rfl⟩ := pi_surj R x
    rw [MonoidHom.mem_ker, hf] at hx
    exact hs ((QuotientGroup.eq_one_iff w).mp hx)
  · apply Subgroup.normalClosure_le_normal
    rintro y (rfl : y = π R a ^ n)
    change f (π R a ^ n) = 1
    rw [← map_pow, hf]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨a, n, Or.inr ⟨rfl, IsConj.refl _⟩, rfl⟩

def Classified (R : Table) := ∀ x : Base R, IsOfFinOrder x →
  ∃ a n, (a, n) ∈ R ∧ ∃ j : ℤ, IsConj x (π R a ^ j)

namespace Initial

abbrev Q := Base seed
def gen (i : Bool) := π seed (FreeGroup.of i)
def letter (i s : Bool) : Q := if s then gen i else gen i ^ 2

theorem cube (i : Bool) : gen i ^ 3 = 1 := by
  unfold gen; rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure ⟨FreeGroup.of i, 3, ⟨rfl, i, IsConj.refl _⟩, rfl⟩

def word (i : Bool) : List Bool → Q
  | [] => 1
  | s :: l => letter i s * word (!i) l

def next (i : Bool) : List Bool → Bool
  | [] => i
  | _ :: l => next (!i) l

theorem append (i : Bool) (l r : List Bool) :
    word i (l ++ r) = word i l * word (next i l) r := by
  induction l generalizing i with
  | nil => simp [word, next]
  | cons s l ih => simp [word, next, ih, mul_assoc]

theorem fuse (i s t : Bool) : ∃ l : List Bool, l.length ≤ 1 ∧
    letter i s * letter i t = word i l := by
  cases s <;> cases t
  · refine ⟨[true], by decide, ?_⟩
    change gen i ^ 2 * gen i ^ 2 = gen i * 1
    rw [← pow_add, show 2 + 2 = (3 + 1 : ℕ) from rfl, pow_succ, cube, one_mul, mul_one]
  · exact ⟨[], by decide, by simpa [word, letter, pow_succ] using cube i⟩
  · exact ⟨[], by decide, by simpa [word, letter, pow_succ'] using cube i⟩
  · exact ⟨[false], by decide, by simp [word, letter, sq]⟩

theorem leading (i s j : Bool) (l : List Bool) :
    ∃ k r, letter i s * word j l = word k r := by
  cases l with
  | nil => exact ⟨i, [s], rfl⟩
  | cons t l =>
    by_cases he : j = i
    · subst j
      obtain ⟨r, hr, h⟩ := fuse i s t
      rw [word, ← mul_assoc, h]
      cases r with
      | nil => exact ⟨!i, l, by simp [word]⟩
      | cons u r =>
        have : r = [] := by simpa using hr
        subst r
        exact ⟨i, u :: l, by simp [word]⟩
    · have : j = !i := by cases j <;> cases i <;> simp_all
      subst j; exact ⟨i, s :: t :: l, rfl⟩

theorem expression (x : Q) : ∃ i l, x = word i l := by
  obtain ⟨w, rfl⟩ := pi_surj seed x
  suffices ∀ i l, ∃ j r, π seed w * word i l = word j r by
    simpa [word] using this true []
  induction w using FreeGroup.induction_on with
  | one => exact fun i l => ⟨i, l, by simp⟩
  | of i => exact fun j l => leading i true j l
  | inv_of i _ =>
    rw [map_inv]
    have he : (π seed (FreeGroup.of i))⁻¹ = letter i false := by
      apply inv_eq_of_mul_eq_one_right
      simpa [letter, gen, pow_succ'] using cube i
    rw [he]; exact leading i false
  | mul w v hw hv =>
    intro i l
    obtain ⟨j, r, h⟩ := hv i l
    rw [map_mul, mul_assoc, h]; exact hw j r

abbrev State := Option (Bool × Bool × List Bool)

def stack (i : Bool) : List Bool → State
  | [] => none
  | s :: l => some (i, s, l)

def push (i : Bool) : State → State
  | none => some (i, true, [])
  | some (j, s, l) => if j = i then
      (if s then some (i, false, l) else stack (!i) l)
    else some (i, true, s :: l)

theorem three (i : Bool) (x : State) : push i (push i (push i x)) = x := by
  rcases x with _ | ⟨j, s, l⟩
  · simp [push, stack]
  · cases i <;> cases j <;> cases s <;> cases l <;> simp [push, stack]

def perm (i : Bool) : Equiv.Perm State :=
  ⟨push i, fun x => push i (push i x), three i, three i⟩

def act : Q →* Equiv.Perm State := QuotientGroup.lift (N seed) (FreeGroup.lift perm) (by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a, n, h, rfl⟩
  obtain ⟨hm, i, hi⟩ : n = 3 ∧ ∃ i, IsConj (FreeGroup.of i) a := h
  obtain ⟨g, rfl⟩ := isConj_iff.mp hi
  change FreeGroup.lift perm ((g * FreeGroup.of i * g⁻¹) ^ n) = 1
  have ht : perm i ^ 3 = 1 := by
    ext x : 1
    rw [pow_succ', sq]; exact three i x
  rw [hm, conj_pow, map_mul, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, ht]
  simp)

theorem run (i : Bool) (l : List Bool) : act (word i l) none = stack i l := by
  induction l generalizing i with
  | nil => simp [stack, word]
  | cons s l ih =>
    rw [word, map_mul, Equiv.Perm.mul_apply, ih]
    have he : act (gen i) = perm i := FreeGroup.lift_apply_of
    cases s
    · simp only [letter, Bool.false_eq_true, ite_false, sq]
      change push i (push i (stack (!i) l)) = _
      cases i <;> cases l <;> simp [stack, push]
    · simp only [letter, ite_true, he]
      change push i (stack (!i) l) = _
      cases i <;> cases l <;> simp [stack, push]

theorem long_order (i : Bool) (l : List Bool) (hne : l ≠ []) (hp : next i l = i) :
    ¬IsOfFinOrder (word i l) := by
  have pow (n : ℕ) : ∃ t, word i l ^ (n+1) = word i t ∧ t ≠ [] := by
    induction n with
    | zero => exact ⟨l, pow_one _, hne⟩
    | succ n ih =>
      obtain ⟨t, ht, _⟩ := ih
      exact ⟨l ++ t, by rw [pow_succ', ht, append, hp], by simp [hne]⟩
  intro h
  obtain ⟨_ | n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  · omega
  obtain ⟨t, ht, hne⟩ := pow n
  rw [ht] at h1
  have he := run i t
  rw [h1, map_one] at he
  cases t <;> simp_all [stack]

theorem word_shape {i j : Bool} {l r : List Bool} (h : word i l = word j r) :
    l = r ∧ (l ≠ [] → i = j) := by
  have he := run i l
  rw [h, run] at he
  cases l <;> cases r <;> simp_all [stack]

theorem end_letter (j i : Bool) (l : List Bool) : l ≠ [] →
    (∃ u, word j l * gen i = word j u) ∨
    (∃ t u, word j l * gen i = word t u ∧ u.length ≤ l.length) := by
  cases l using List.reverseRecOn with
  | nil => simp
  | append_singleton r s =>
    intro _
    rw [append, word, word, mul_one, mul_assoc]
    by_cases h : next j r = i
    · obtain ⟨u, hu, hf⟩ := fuse i s true
      refine Or.inr ⟨j, r ++ u, ?_, by simp; omega⟩
      rw [append, h]; exact congrArg (word j r * ·) hf
    · have he : (!(next j r)) = i := by cases i <;> simp_all
      exact Or.inl ⟨r ++ [s, true], by rw [append, word, he]; simp [word, letter]⟩

theorem central (i : Bool) (x : Q) (hc : Commute x (gen i)) : ∃ j : ℤ, x = gen i ^ j := by
  have disj (j : Bool) (l : List Bool) (h : j ≠ i) (hl : l ≠ [])
      (hcomm : Commute (word j l) (gen i)) : False := by
    have eq : gen i * word j l = word i (true :: l) := by
      have e : j = !i := by cases i <;> cases j <;> simp_all
      rw [e]; rfl
    rw [← hcomm.eq] at eq
    rcases end_letter j i l hl with ⟨u, hu⟩ | ⟨t,u,hu,hlen⟩
    · exact h ((word_shape (eq.symm.trans hu)).2 (by simp)).symm
    · have := (word_shape (eq.symm.trans hu)).1
      simp [← this] at hlen
  obtain ⟨j, l, rfl⟩ := expression x
  cases l with
  | nil => exact ⟨0, by simp [word]⟩
  | cons s l =>
    by_cases he : j = i
    · subst j
      have c1 : Commute (letter i s) (gen i) := by
        cases s
        · exact (Commute.refl _).pow_left 2
        · exact Commute.refl _
      rw [word] at hc
      have ct : Commute (word (!i) l) (gen i) := by
        have eq := hc.eq
        rw [mul_assoc, ← mul_assoc (gen i), ← c1.eq, mul_assoc (letter i s)] at eq
        exact mul_left_cancel eq
      have hn : l = [] := by by_contra h; exact disj _ _ (by simp) h ct
      subst l
      cases s
      · exact ⟨2, by simp [word, letter]⟩
      · exact ⟨1, by simp [word, letter]⟩
    · exact (disj j _ he (by simp) hc).elim

theorem classified : Classified seed := by
  classical
  intro x hx
  let P (n : ℕ) := ∃ i l, IsConj x (word i l) ∧ l.length = n
  have ex : ∃ n, P n := by
    obtain ⟨i, l, rfl⟩ := expression x
    exact ⟨_, i, l, IsConj.refl _, rfl⟩
  obtain ⟨i, l, h, hl⟩ := Nat.find_spec ex
  have hord : IsOfFinOrder (word i l) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← hg, conj_pow, he]; simp⟩
  refine ⟨FreeGroup.of i, 3, ⟨rfl, i, IsConj.refl _⟩, ?_⟩
  cases l with
  | nil => exact ⟨0, by simpa [word] using h⟩
  | cons s l =>
    cases l using List.reverseRecOn with
    | nil =>
      cases s
      · exact ⟨2, by simpa [word, letter, gen] using h⟩
      · exact ⟨1, by simpa [word, letter, gen] using h⟩
    | append_singleton r t =>
      have hne : next i (s :: (r ++ [t])) ≠ i := fun e => long_order _ _ (by simp) e hord
      have he : next (!i) r = i := by
        have hnext : ∀ k, next k (r ++ [t]) = !(next k r) := by
          clear * - r t
          induction r with
          | nil => intro; rfl
          | cons a r ih => intro k; exact ih (!k)
        rw [next, hnext] at hne
        cases i <;> simp_all
      obtain ⟨u, hu, hf⟩ := fuse i t s
      have shorter : P (r ++ u).length := by
        refine ⟨!i, r ++ u, h.trans (isConj_iff.mpr ⟨(letter i s)⁻¹, ?_⟩), rfl⟩
        rw [word, inv_mul_cancel_left, inv_inv, append, he, word, word, mul_one,
          mul_assoc, hf, append, he]
      have hm := Nat.find_min' ex shorter
      simp only [List.length_cons, List.length_append] at hl hm
      omega

theorem tame : Tame Q := by
  let f (p : Bool × Bool) := letter p.1 p.2
  refine ⟨Set.range f, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨⟨i,s⟩,rfl⟩
    change Regular (letter i s)
    have hsq : (gen i ^ 2)^2 = gen i := by
      rw [← pow_mul, show 2 * 2 = (3+1 : ℕ) from rfl, pow_succ, cube, one_mul]
    refine ⟨⟨3, by decide, ?_⟩, ?_⟩
    · cases s
      · change (gen i ^ 2)^3 = 1
        rw [← pow_mul, mul_comm 2, pow_mul, cube, one_pow]
      · exact cube i
    · intro y hy
      have he : Commute y (gen i) := by
        cases s
        · change Commute y (gen i ^ 2) at hy
          exact hsq ▸ hy.pow_right 2
        · exact hy
      obtain ⟨j, rfl⟩ := central i y he
      exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, cube i⟩).zpow
  · intro t ht hne
    obtain ⟨a, n, ha, j, hj⟩ := classified t ht
    obtain ⟨i, hi⟩ := ha.2
    obtain ⟨g, hg⟩ := isConj_iff.mp hi
    have hconj : IsConj (gen i ^ j) (π seed a ^ j) := by
      refine isConj_iff.mpr ⟨π seed g, ?_⟩
      change g * FreeGroup.of i * g⁻¹ = a at hg
      rw [← hg, map_mul, map_mul, map_inv, conj_zpow]; rfl
    have h := hj.trans hconj.symm
    obtain ⟨l, hl, he⟩ := Line.centered (b := gen i) (q := MonoidHom.id Q)
      (n := 3) (cube i) (by decide) j
    change gen i ^ l = gen i ^ j at he
    rw [← he] at h
    rw [Int.abs_eq_natAbs] at hl
    have hh : l = -1 ∨ l = 0 ∨ l = 1 := by omega
    rcases hh with rfl | rfl | rfl
    · have hi : gen i ^ (-1 : ℤ) = letter i false := by
        rw [zpow_neg_one]; apply inv_eq_of_mul_eq_one_right
        simpa [letter, pow_succ'] using cube i
      rw [hi] at h
      exact ⟨_, ⟨(i,false), rfl⟩, h⟩
    · obtain ⟨g', h'⟩ := isConj_iff.mp h.symm
      exact (hne (by rw [← h']; simp)).elim
    · rw [zpow_one] at h; exact ⟨_, ⟨(i,true), rfl⟩, h⟩

end Initial

def Closed (R : Table) := ∀ a n, (a,n) ∈ R → ∀ d, IsConj a d → (d,n) ∈ R

theorem classified_handles {R : Table} (hr : Classified R) (hc : Closed R)
    (w : F) (hw : IsOfFinOrder (π R w)) : Handles R w := by
  obtain ⟨a, n, ha, j, hj⟩ := hr _ hw
  obtain ⟨x, hx⟩ := isConj_iff.mp hj.symm
  obtain ⟨g, rfl⟩ := pi_surj R x
  refine ⟨g*a*g⁻¹, n, hc a n ha _ (isConj_iff.mpr ⟨g, rfl⟩), j, ?_⟩
  have he : π R w = π R ((g*a*g⁻¹) ^ j) := by
    rw [← hx, conj_zpow, map_mul, map_mul, map_inv, map_zpow]
  exact QuotientGroup.eq_iff_div_mem.mp he

theorem fill_classifies {R : Table} (hr : Classified R) (a : F) (L : Line (π R a)) :
    ∃ m, ∀ n : ℕ, m < n → Odd n → Classified (fill R a n) := by
  obtain ⟨m, hm⟩ := L.torsion_lifts
  refine ⟨m, ?_⟩
  intro n hn ho t ht
  obtain ⟨f, hs, hk, hf⟩ := fill_quotient R a n
  obtain ⟨x, rfl⟩ := hs t
  obtain ⟨y, he, hy | ⟨j, rfl⟩⟩ := hm n hn ho f hk x ht
  · obtain ⟨d, l, hd, j, hj⟩ := hr y hy
    obtain ⟨u, hu⟩ := isConj_iff.mp hj
    refine ⟨d, l, Or.inl hd, j, he.trans (isConj_iff.mpr ⟨f u, ?_⟩)⟩
    rw [← map_inv, ← map_mul, ← map_mul, hu, map_zpow, hf]
  · exact ⟨a, n, Or.inr ⟨rfl, IsConj.refl _⟩, j, by simpa [hf] using he⟩

/-- Only infinite-order elements appear in the inductive geometric requirement. -/
def PersistentLines : Prop := ∃ P : Table → Prop, P seed ∧
    ∀ R, P R → Valid R → ∀ w, ¬ IsOfFinOrder (π R w) → ∃ a,
      (∃ j : ℤ, π R w = π R a ^ j) ∧ Nonempty (Line (π R a)) ∧
      ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 3 ∣ n ∧ Odd n ∧ P (fill R a n)

section Geometry
variable {B : Type} [Group B]

/-- Uniformly approximate points at all integer positions on a segment from `1` to `x`. -/
def HasSegments (L : B → ℤ) : Prop := ∃ e : ℤ, 0 ≤ e ∧
  ∀ (x : B) (t : ℤ), 0 ≤ t → t ≤ L x → ∃ y, L y ≤ t + e ∧ L (y⁻¹*x) ≤ L x - t + e

structure Road (B : Type) [Group B] where
  L : B → ℤ
  c : ℤ
  pos : 0 < c
  proper : ∀ d, Set.Finite {g | L g ≤ d}
  nn : ∀ g, 0 ≤ L g
  inv : ∀ g, L g⁻¹ = L g
  tri : ∀ x y, L (x*y) ≤ L x + L y
  four : ∀ x y z, L (x*y) + L (y*z) ≤ max (L x + L z) (L (x*y*z) + L y) + c
  seg : HasSegments L

namespace Road

variable (D : Road B)

theorem between_four (g u v : B) : D.L g + D.L (u⁻¹ * v) ≤
    max (D.L u + D.L (g⁻¹ * v)) (D.L v + D.L (g⁻¹ * u)) + D.c := by
  have h := D.four u (u⁻¹ * g) (g⁻¹ * v)
  rw [mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left,
    ← D.inv (u⁻¹ * g), mul_inv_rev, inv_inv] at h
  exact h

theorem central_segments (x : B) : ∃ C : ℤ, D.c ≤ C ∧ ∀ g, Commute x g →
    ∀ t : ℤ, 0 ≤ t → t ≤ D.L g → ∃ y,
      Commute x y ∧ D.L y ≤ t + C ∧ D.L (y⁻¹ * g) ≤ D.L g - t + C := by
  obtain ⟨e,he,hseg⟩ := D.seg
  let S := {a | D.L a ≤ D.L x + 2*e + D.c ∧ ∃ u : B, u⁻¹ * x * u = a}
  have hf : S.Finite := (D.proper _).subset (fun _ h => h.1)
  have : Fintype S := hf.fintype
  choose rep hrep using fun a : S => a.property.2
  obtain ⟨r, hr⟩ := (Set.finite_range (fun a => D.L (rep a))).bddAbove
  refine ⟨max D.c (r+e), le_max_left _ _, ?_⟩
  intro g hg t ht ht'
  obtain ⟨u, hu, hv⟩ := hseg g t ht ht'
  have hb : D.L (u⁻¹ * x * u) ≤ D.L x + 2*e + D.c := by
    have h := D.between_four g u (x*u)
    have h1 := D.tri x (g⁻¹*u)
    have h2 := D.tri x u
    rw [← mul_assoc u⁻¹, ← mul_assoc g⁻¹, ← hg.inv_right.eq, mul_assoc x] at h
    rw [← D.inv (u⁻¹*g), mul_inv_rev, inv_inv] at hv
    omega
  let a : S := ⟨_, hb, u, rfl⟩
  have ha : (rep a)⁻¹ * x * rep a = u⁻¹ * x * u := hrep a
  have hr' : D.L (rep a) ≤ r := hr ⟨a, rfl⟩
  refine ⟨u * (rep a)⁻¹, ?_, ?_, ?_⟩
  · change x * _ = _ * x
    simpa [mul_assoc] using (congrArg (fun z => u*z*(rep a)⁻¹) ha).symm
  · have := D.tri u (rep a)⁻¹; rw [D.inv] at this; omega
  · rw [mul_inv_rev, inv_inv, mul_assoc]
    have := D.tri (rep a) (u⁻¹*g); omega

theorem double_estimate (x : B) : ∃ K : ℤ, D.c ≤ K ∧ ∀ i : ℕ,
    2 * D.L (x ^ i) - K ≤ D.L (x ^ (i+i)) := by
  obtain ⟨C, hc, hs⟩ := D.central_segments x
  have hpos := D.pos
  refine ⟨30*C, by omega, ?_⟩
  intro i
  rw [pow_add]
  let z := x^i
  change 2*D.L z - _ ≤ D.L (z*z)
  have hnn := D.nn z
  by_cases hsmall : D.L z ≤ 15*C
  · have := D.nn (z*z); omega
  obtain ⟨y, hy, hl, hr⟩ := hs z ((Commute.refl x).pow_right i) (D.L z / 2) (by omega) (by omega)
  have hzy : Commute z y := hy.pow_left i
  have h1 := D.four y (y⁻¹*z) y
  rw [mul_inv_cancel_left, mul_assoc y⁻¹, hzy.eq, inv_mul_cancel_left] at h1
  have h2 := D.four z y (y⁻¹*z)
  rw [mul_inv_cancel_left, mul_assoc z y, mul_inv_cancel_left, hzy.eq] at h2
  omega

theorem multiple (x : B) : ∃ K : ℤ, D.c ≤ K ∧ ∀ (i j : ℕ), 0 < j →
    j * (D.L (x ^ i) - K) ≤ D.L (x ^ (i*j)) ∧ D.L (x ^ (i*j)) ≤ j * D.L (x ^ i) := by
  obtain ⟨C,hc,hc2⟩ := D.double_estimate x
  have hp := D.pos
  refine ⟨5*C, by omega, ?_⟩
  intro i j hj
  let z := x ^ i
  have h2 : 2*D.L z - C ≤ D.L (z*z) := by simpa [pow_add, z] using hc2 i
  have step (hbig : 5*C < D.L z) (m : ℕ) :
      D.L (z ^ m) + D.L z - 2*C ≤ D.L (z ^ (m+1)) ∨ m = 0 := by
    induction m with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      by_cases hm : m = 0
      · subst m; rw [pow_one, pow_two]; omega
      have h := D.four (z^m) z z
      rw [← pow_succ, ← pow_succ] at h
      omega
  rw [pow_mul]
  change (j:ℤ) * (D.L z - 5*C) ≤ D.L (z^j) ∧ D.L (z^j) ≤ (j:ℤ)*D.L z
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j; simp; omega
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hu := D.tri (z^j) z
    rw [← pow_succ] at hu
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    by_cases hbig : 5*C < D.L z
    · have := (step hbig j).resolve_right hj0; omega
    · have hj' : (j:ℤ) * (D.L z - 5*C) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have := D.nn (z^(j+1)); omega

theorem unbounded (x : B) (hx : ¬IsOfFinOrder x) (M : ℤ) :
    ∃ n : ℕ, 0 < n ∧ M < D.L (x ^ n) := by
  by_contra! h
  have hf : (Set.range fun i : ℕ => x ^ (i+1)).Finite := by
    apply (D.proper M).subset
    rintro _ ⟨i,rfl⟩; exact h _ (by omega)
  have hi : Function.Injective (fun i : ℕ => x ^ (i+1)) := by
    intro i j e
    change x ^ (i+1) = x ^ (j+1) at e
    have aux (u v : ℕ) (hv : u < v) (he : x^u = x^v) : False := by
      apply hx
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨v-u, by omega, ?_⟩
      rw [← mul_right_cancel_iff (a := x^u), ← pow_add, Nat.sub_add_cancel hv.le, one_mul, he]
    rcases lt_trichotomy i j with hj|hj|hj
    · exact (aux _ _ (by omega) e).elim
    · exact hj
    · exact (aux _ _ (by omega) e.symm).elim
  exact (Set.infinite_range_of_injective hi) hf

theorem slope (x : B) (hx : ¬IsOfFinOrder x) : ∃ (s : ℝ) (K : ℤ), 0 < s ∧ D.c ≤ K ∧
    ∀ n : ℕ, 0 < n → s * n ≤ D.L (x ^ n) ∧ (D.L (x ^ n) : ℝ) ≤ s * n + K := by
  obtain ⟨K, hk, h⟩ := D.multiple x
  let S : Set ℝ := {s | ∃ n : ℕ, 0 < n ∧ s = (D.L (x ^ n) : ℝ) / n}
  have hne : S.Nonempty := ⟨_, 1, Nat.zero_lt_one, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact div_nonneg (by exact_mod_cast D.nn _) (by positivity)
  have lb (i : ℕ) (hi : 0 < i) : (D.L (x ^ i) : ℝ) - K ≤ sInf S * i := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < i)).mp
    apply le_csInf hne
    rintro _ ⟨j, hj, rfl⟩
    have hu := (h j i hi).2
    rw [mul_comm j i] at hu
    have hl := (h i j hj).1.trans hu
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < i) (by positivity : (0 : ℝ) < j),
      mul_comm _ (j:ℝ), mul_comm _ (i:ℝ)]
    exact_mod_cast hl
  obtain ⟨i, hi, hi'⟩ := D.unbounded x hx K
  have hpos : 0 < sInf S := by
    have hp : 0 < (D.L (x^i) : ℝ) - K := sub_pos.mpr (by exact_mod_cast hi')
    exact pos_of_mul_pos_left (hp.trans_le (lb i hi)) (by positivity)
  refine ⟨sInf S, K, hpos, hk, ?_⟩
  intro n hn
  exact ⟨(le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp (csInf_le hb ⟨n, hn, rfl⟩),
    sub_le_iff_le_add.mp (lb n hn)⟩

set_option maxHeartbeats 800000 in
-- Normalizing the length requires many estimates involving floors and real casts.
include D in
theorem normalized (x : B) (hx : ¬IsOfFinOrder x) :
    ∃ E : Road B, ∀ i : ℤ, |i| - E.c ≤ E.L (x ^ i) ∧ E.L (x ^ i) ≤ |i| + E.c := by
  obtain ⟨s, K, hs, hk, h⟩ := D.slope x hx
  obtain ⟨e,he,hseg⟩ := D.seg
  have hc := D.pos
  have hk0 := D.nn 1
  let L (g : B) : ℤ := ⌊(D.L g : ℝ) / s⌋ + 1
  have hlo (g : B) : (D.L g : ℝ) < s * (L g : ℝ) := by
    have hh := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one ((D.L g : ℝ) / s))
    dsimp [L]; push_cast; linarith
  have hup (g : B) : s * (L g : ℝ) ≤ (D.L g : ℝ) + s := by
    have hh := (le_div_iff₀ hs).mp (Int.floor_le ((D.L g : ℝ) / s))
    dsimp [L]; push_cast; linarith
  obtain ⟨c,hc'⟩ := exists_int_gt (((K:ℝ) + e + D.L 1 + 4*s + 2) / s)
  have hmax := (div_lt_iff₀ hs).mp hc'
  have hK : (D.c : ℝ) ≤ K := by exact_mod_cast hk
  have hE : (0:ℝ) ≤ e := by exact_mod_cast he
  have hD : (0:ℝ) < D.c := by exact_mod_cast hc
  have hz : (0:ℝ) ≤ D.L 1 := by exact_mod_cast hk0
  have hC : 0 < c := by
    have : (0:ℝ) < c := pos_of_mul_pos_left (show 0 < (c:ℝ)*s by linarith) hs.le
    exact_mod_cast this
  have scale (a b : ℤ) (hab : s * (a:ℝ) ≤ s * (b:ℝ)) : a ≤ b := by
    exact_mod_cast (le_of_mul_le_mul_left hab hs)
  have sum4 (g a b d : B) (ht : D.L g + D.L a ≤ D.L b + D.L d + D.c) :
      L g + L a ≤ L b + L d + c := by
    have hh : (D.L g : ℝ) + D.L a ≤ (D.L b : ℝ) + D.L d + D.c := by exact_mod_cast ht
    apply scale; push_cast; linarith [hlo b, hlo d, hup g, hup a]
  refine ⟨⟨L, c, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d
    obtain ⟨m,hm⟩ := exists_int_gt (s * (d:ℝ))
    apply (D.proper m).subset
    intro g hg
    change L g ≤ d at hg
    have hh : (D.L g : ℝ) < m := (hlo g).trans_le ((mul_le_mul_of_nonneg_left
      (show (L g : ℝ) ≤ d by exact_mod_cast hg) hs.le).trans hm.le)
    exact le_of_lt (by exact_mod_cast hh : D.L g < m)
  · intro g; apply scale
    have h0 : (0:ℝ) ≤ D.L g := by exact_mod_cast D.nn g
    push_cast; linarith [hlo g]
  · intro g; simp [L, D.inv]
  · intro g a
    have hh : (D.L (g*a) : ℝ) ≤ (D.L g : ℝ) + D.L a := by exact_mod_cast D.tri g a
    have : L (g*a) < L g + L a + 1 := by
      have hlt : s * (L (g*a) : ℝ) < s * ((L g:ℝ) + L a + 1) := by
        linarith [hlo g, hlo a, hup (g*a)]
      exact_mod_cast (lt_of_mul_lt_mul_left hlt hs.le)
    omega
  · intro a b d
    have hf := D.four a b d
    rcases le_total (D.L a + D.L d) (D.L (a*b*d) + D.L b) with hu | hu
    · rw [max_eq_right hu] at hf
      have := sum4 _ _ _ _ hf; omega
    · rw [max_eq_left hu] at hf
      have := sum4 _ _ _ _ hf; omega
  · refine ⟨c, hC.le, ?_⟩
    intro g t ht ht'
    let k : ℤ := min (D.L g) ⌊s*(t:ℝ)⌋
    have ht0 : (0:ℝ) ≤ t := by exact_mod_cast ht
    have hk1 : 0 ≤ k := le_min (D.nn _) (Int.floor_nonneg.mpr (mul_nonneg hs.le ht0))
    have hk2 : (k:ℝ) ≤ s*(t:ℝ) := by
      exact (show (k:ℝ) ≤ (⌊s*(t:ℝ)⌋ : ℝ) by exact_mod_cast min_le_right _ _).trans (Int.floor_le _)
    have hk3 : s*(t:ℝ) ≤ (k:ℝ) + s + 1 := by
      have hgt : s*(t:ℝ) ≤ s * (L g:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ht') hs.le
      unfold k; rw [Int.cast_min]; rcases le_total (D.L g:ℝ) (⌊s*(t:ℝ)⌋:ℝ) with h' | h'
      · rw [min_eq_left h']; linarith [hup g]
      · rw [min_eq_right h']; linarith [Int.lt_floor_add_one (s*(t:ℝ))]
    obtain ⟨y,hy,hy'⟩ := hseg g k hk1 (min_le_left _ _)
    have h1 : (D.L y:ℝ) ≤ (k:ℝ)+e := by exact_mod_cast hy
    have h2 : (D.L (y⁻¹*g):ℝ) ≤ (D.L g:ℝ)-k+e := by exact_mod_cast hy'
    refine ⟨y, scale _ _ ?_, scale _ _ ?_⟩
    · push_cast; linarith [hup y]
    · push_cast; linarith [hup (y⁻¹*g), hlo g]
  · have pos (n : ℕ) : (n:ℤ) - c ≤ L (x^n) ∧ L (x^n) ≤ (n:ℤ) + c := by
      cases n with
      | zero =>
        simp only [pow_zero, Nat.cast_zero]
        constructor <;> apply scale <;> push_cast <;> linarith [hlo 1, hup 1]
      | succ n =>
        obtain ⟨h1, h2⟩ := h _ (Nat.succ_pos n)
        constructor <;> apply scale <;> push_cast <;> push_cast at h1 h2 <;>
          linarith [hlo (x^(n+1)), hup (x^(n+1))]
    intro i
    change |i| - c ≤ L (x^i) ∧ L (x^i) ≤ |i| + c
    have hi (g : B) : L g⁻¹ = L g := by simp [L,D.inv]
    rcases Int.eq_nat_or_neg i with ⟨n, rfl|rfl⟩
    · simpa using pos n
    · rw [zpow_neg, hi, zpow_natCast, abs_neg]; simpa using pos n

end Road

namespace Road
variable (D : Road B)

def Straight (x : B) := ∀ i : ℤ, |i| - D.c ≤ D.L (x ^ i) ∧ D.L (x ^ i) ≤ |i| + D.c

theorem close_power {x : B} (h : D.Straight x) (g : B) (hg : Commute g x) :
    ∃ k : ℤ, D.L (g * x ^ k) ≤ 15 * D.c := by
  let P (n : ℤ) := ∃ k : ℤ, D.L (g*x^k) = n
  have he : ∃ n, P n := ⟨_, 0, rfl⟩
  obtain ⟨_, ⟨k,rfl⟩, hm⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, by rintro _ ⟨l,rfl⟩; exact D.nn _⟩ he
  let y := g*x^k
  have hy : Commute y x := hg.mul_left ((Commute.refl x).zpow_left k)
  have low (i : ℤ) : D.L y + |i| - 12 * D.c ≤ D.L (x^i*y) := by
    have hc := D.pos
    have hmin (j : ℤ) : D.L y ≤ D.L (x^j*y) := by
      rw [← (hy.zpow_right j).eq]
      apply hm
      exact ⟨k+j, by simp [y, zpow_add, mul_assoc]⟩
    by_cases hs : |i| ≤ 8*D.c
    · have := hmin i; omega
    let j := if i < 0 then -(5*D.c) else 5*D.c
    have hj : |j| = 5*D.c ∧ |i-j| = |i| - 5*D.c := by
      unfold j; simp only [Int.abs_eq_natAbs] at hs ⊢; split <;> omega
    have h1 := D.four (x ^ (i-j)) (x ^ j) y
    rw [← zpow_add, sub_add_cancel] at h1
    have := h i; have := h (i-j); have := h j; have := hmin j; omega
  let j := 30*D.c
  have hc := D.pos
  have hj : |j| = 30*D.c := abs_of_pos (by unfold j; omega)
  have he := D.four (x^j) y (x^(-j))
  have eq : x^j*y*x^(-j) = y := by
    rw [← (hy.zpow_right j).eq, mul_assoc y, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  rw [eq, (hy.zpow_right (-j)).eq] at he
  have := low j; have h1 := low (-j); have := h j; have h2 := h (-j)
  rw [abs_neg] at h1 h2
  exact ⟨k, show D.L y ≤ _ by omega⟩

theorem tame_free (ht : Tame B) {x : B} (hx : ¬IsOfFinOrder x) {t : B}
    (h : Commute t x) (hf : IsOfFinOrder t) : t = 1 := by
  by_contra hn
  obtain ⟨S, _, hr, hs⟩ := ht
  obtain ⟨u, hu, hc⟩ := hs _ hf hn
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  have he : Commute (g*x*g⁻¹) u := by
    rw [← hg]
    change g*x*g⁻¹*(g*t*g⁻¹) = g*t*g⁻¹*(g*x*g⁻¹)
    simp [mul_assoc, ← mul_assoc t x, h.eq]
  obtain ⟨n,hp,heq⟩ := isOfFinOrder_iff_pow_eq_one.mp ((hr _ hu).2 _ he)
  rw [conj_pow] at heq
  apply hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,by
    simpa [mul_assoc] using congrArg (fun z => g⁻¹*z*g) heq⟩

open Subgroup in
open scoped IsMulCommutative in
include D in
theorem cyclic (ht : Tame B) {x : B} (hx : ¬IsOfFinOrder x) :
    IsCyclic (centralizer ({x} : Set B)) := by
  classical
  obtain ⟨E, hE⟩ := D.normalized x hx
  let G := centralizer ({x} : Set B)
  let a : G := ⟨x, mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
  have cent (g : G) : Commute g a := Subtype.ext (mem_centralizer_singleton_iff.mp g.property).eq
  let J := zpowers a
  have fin : Finite (G ⧸ J) := by
    let S := {g : G | E.L g ≤ 15 * E.c}
    have hs : S.Finite := by
      change ((fun g : G => (g : B)) ⁻¹' {g | E.L g ≤ 15 * E.c}).Finite
      exact (E.proper (15*E.c)).preimage (Set.injOn_of_injective (show
        Function.Injective (fun g : G => (g : B)) from Subtype.val_injective))
    have : Fintype S := hs.fintype
    apply Finite.of_surjective (fun g : S => QuotientGroup.mk (s := J) g.val)
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := E.close_power hE g (mem_centralizer_singleton_iff.mp g.property)
    refine ⟨⟨g*a^i, ?_⟩, ?_⟩
    · change E.L (((g*a^i : G) : B)) ≤ _
      simpa [a] using hi
    · change (↑(g*a^i) : G ⧸ J) = ↑g
      symm
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact mem_zpowers_iff.mpr ⟨i, rfl⟩
  have hf : J.FiniteIndex := finiteIndex_of_finite_quotient
  let φ : G →* J := MonoidHom.transfer (MonoidHom.id J)
  refine isCyclic_of_injective φ ((injective_iff_map_eq_one φ).mpr ?_)
  intro g hg
  have key (k : ℕ) (u : G) (hu : u⁻¹ * g^k * u ∈ J) : u⁻¹ * g^k * u = g^k := by
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hu
    have hh := (cent u).zpow_right i
    rw [hi] at hh
    simpa [mul_assoc] using (congrArg (fun z => z*u⁻¹) hh.eq).symm
  have he := MonoidHom.transfer_eq_pow (MonoidHom.id J) g key
  change φ g = _ at he
  rw [hg] at he
  have hpow : g ^ J.index = 1 := (congrArg Subtype.val he).symm
  apply Subtype.ext
  apply tame_free ht hx (mem_centralizer_singleton_iff.mp g.property)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨J.index, J.index_pos, by
    simpa using congrArg (fun u : G => (u : B)) hpow⟩

theorem infinite_zpow {x : B} (hx : ¬IsOfFinOrder x) {i : ℤ} (hi : i ≠ 0) :
    ¬IsOfFinOrder (x^i) := by
  intro h
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hu : (x^i.natAbs)^m = 1 := by
    rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
    · simpa using he
    · simpa [inv_pow] using he
  apply hx; exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.mul_pos (Int.natAbs_pos.mpr hi) hm, by rw [pow_mul]; exact hu⟩

include D in
theorem comm_power (ht : Tame B) {x : B} (hx : ¬IsOfFinOrder x) {i : ℤ} (hi : i ≠ 0)
    {g : B} (h : Commute g (x ^ i)) : Commute g x := by
  let G := Subgroup.centralizer ({x^i} : Set B)
  have hG : IsCyclic G := D.cyclic ht (infinite_zpow hx hi)
  let a : G := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr h⟩
  let b : G := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).zpow_right _)⟩
  obtain ⟨u,hu⟩ := exists_zpow_surjective G
  obtain ⟨j,hj⟩ := hu a
  obtain ⟨k,hk⟩ := hu b
  have he : Commute a b := by rw [← hj, ← hk]; exact (Commute.refl u).zpow_zpow _ _
  exact congrArg (fun z : G => (z : B)) he.eq

include D in
theorem comm_square (ht : Tame B) {x g : B} (hx : ¬IsOfFinOrder x) (h : Commute (g * g) x) :
    Commute g x := by
  by_cases hg : IsOfFinOrder g
  · have he : g*g = 1 := tame_free ht hx h (by simpa [sq] using hg.pow (n := 2))
    by_cases hn : g = 1
    · rw [hn]; exact Commute.one_left _
    obtain ⟨S,_,hr,hs⟩ := ht
    obtain ⟨u,hu,hu'⟩ := hs g hg hn
    obtain ⟨a,ha⟩ := isConj_iff.mp hu'.symm
    obtain ⟨n,⟨k,rfl⟩,hk⟩ := (hr u hu).1
    have hp : g^(2*k+1) = 1 := by rw [← ha, conj_pow, hk]; simp
    rw [pow_succ, pow_mul, sq, he, one_pow, one_mul] at hp
    contradiction
  · exact (D.comm_power ht hg (i := 2) (by decide) (by simpa [sq] using h.symm)).symm

theorem conj_exp_le {x : B} (h : D.Straight x) (g : B) (i j : ℤ)
    (he : x ^ i = g * x ^ j * g⁻¹) : |i| ≤ |j| := by
  by_contra! hv
  let k := 2 * (D.L g + D.c) + 1
  have hc := D.pos; have hg := D.nn g
  have hk : 0 < k := by unfold k; omega
  have h1 := (h (i*k)).1
  have h2 := (h (j*k)).2
  have eq : x ^ (i*k) = g * x ^ (j*k) * g⁻¹ := by
    rw [zpow_mul, he, conj_zpow, zpow_mul]
  rw [eq, abs_mul, abs_of_pos hk] at h1
  rw [abs_mul, abs_of_pos hk] at h2
  have h3 := D.tri (g*x^(j*k)) g⁻¹
  rw [D.inv] at h3
  have h4 := D.tri g (x^(j*k))
  have h5 := mul_le_mul_of_nonneg_right (show |j|+1 ≤ |i| by omega) hk.le
  rw [add_mul, one_mul] at h5
  omega

include D in
theorem primitive (ht : Tame B) {x : B} (hx : ¬IsOfFinOrder x) :
    ∃ b : B, (∃ j : ℤ, x = b ^ j) ∧ ∃ L : Line b, HasSegments L.L := by
  let G := Subgroup.centralizer ({x} : Set B)
  have hG : IsCyclic G := D.cyclic ht hx
  obtain ⟨a, ha⟩ := exists_zpow_surjective G
  let b : B := a.val
  have gen (g : B) (h : Commute g x) : ∃ i : ℤ, g = b^i := by
    obtain ⟨i,hi⟩ := ha ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr h⟩
    exact ⟨i, (congrArg (fun z : G => (z : B)) hi).symm⟩
  obtain ⟨m,hm⟩ := gen x (Commute.refl _)
  have hb : ¬IsOfFinOrder b := fun h => hx (hm.symm ▸ (h.zpow (i := m)))
  obtain ⟨E,hE⟩ := D.normalized b hb
  have hs : E.Straight b := hE
  have mal (g : B) (hg : ¬∃ k : ℤ, g = b^k) (i j : ℤ) (he : b^i*g*b^j = g) : i = 0 := by
    by_contra hn
    have heq : b^i = g * b^(-j) * g⁻¹ := by
      rw [zpow_neg, ← eq_mul_inv_iff_mul_eq.mpr he, mul_inv_cancel_right]
    have heq' : b^(-j) = g⁻¹ * b^i * g := by rw [heq]; simp [mul_assoc]
    have h1 := E.conj_exp_le hs g i (-j) heq
    have h2 := E.conj_exp_le hs g⁻¹ (-j) i (by simpa using heq')
    have hc : Commute (g*g) (b^i) := by
      have e : -j = i ∨ -j = -i := by
        simp only [Int.abs_eq_natAbs] at h1 h2; omega
      rcases e with e | e
      · rw [e] at heq
        have hcomm : Commute g (b^i) := by
          exact (eq_mul_inv_iff_mul_eq.mp heq).symm
        exact hcomm.mul_left hcomm
      · rw [e, zpow_neg] at heq
        have hh : (b^i)⁻¹ = g * b^i * g⁻¹ := by
          simpa [mul_assoc] using congrArg Inv.inv heq
        exact (eq_mul_inv_iff_mul_eq.mp (show b ^ i = g*g*b^i*(g*g)⁻¹ by
          calc
            _ = g * (g * b^i * g⁻¹) * g⁻¹ := by rw [← hh]; exact heq
            _ = _ := by simp [mul_assoc])).symm
    have hc' := D.comm_power ht hb hn hc
    apply hg
    apply gen
    rw [hm]
    exact (D.comm_square ht hb hc').zpow_right _
  exact ⟨b, ⟨m,hm⟩, ⟨E.L, E.c, E.pos, E.proper, E.nn, E.inv, E.tri, E.four,
    fun i => (hE i).1, fun i => (hE i).2, mal⟩, E.seg⟩

end Road

noncomputable section
namespace Projection
variable {I X : Type} (D : Projection I X)

open Classical in
def cuts (T : ℤ) (x y : X) : Finset I :=
  (D.supp x y).toFinset.filter (fun i => T < D.cost x y i + 4*D.m)

theorem cuts_iff {T : ℤ} (hT : 4 * D.m ≤ T) (x y : X) (i : I) :
    i ∈ D.cuts T x y ↔ T < D.cost x y i + 4*D.m := by
  simp only [cuts, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

theorem cuts_angle {T : ℤ} (hT : 4 * D.m ≤ T) (x y : X) (i : I) :
    i ∈ D.cuts T x y ↔ x ≠ D.v i ∧ y ≠ D.v i ∧ T < |D.p i y - D.p i x| := by
  rw [D.cuts_iff hT]; unfold cost
  split
  · simp_all [not_lt.mpr hT]; tauto
  · simp_all; omega

def count (T : ℤ) (x y : X) : ℤ := (D.cuts T x y).card

theorem count_nn (T : ℤ) (x y : X) : 0 ≤ D.count T x y := Int.natCast_nonneg _

theorem count_zero {T : ℤ} (hT : 4 * D.m ≤ T) (x y : X) : D.count T x y = 0 ↔
    ∀ i, x ≠ D.v i → y ≠ D.v i → |D.p i y - D.p i x| ≤ T := by
  simp [count, Finset.card_eq_zero, Finset.ext_iff, D.cuts_angle hT]

theorem count_swap (T : ℤ) (x y : X) : D.count T x y = D.count T y x := by
  have h : D.cost x y = D.cost y x := funext (D.cost_swap x y)
  simp [count, cuts, h]

theorem count_le {T : ℤ} (hT : 4 * D.m ≤ T) (x y z : X) (i : I)
    (hz : ∀ k, z = D.v k → k = i) :
    D.count T x y ≤ D.count T x z + D.count T z y + 3 := by
  classical
  obtain ⟨a,ha⟩ := D.exceptions x y z i
  obtain ⟨b,hb⟩ := D.exceptions y x z i
  have sub : D.cuts T x y ⊆ insert i (insert a (insert b (D.cuts T x z ∪ D.cuts T z y))) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_union]
    obtain ⟨hx,hy,hxy⟩ := (D.cuts_angle hT x y k).mp hk
    by_cases he : z = D.v k
    · exact Or.inl (hz k he)
    by_cases h1 : T < |D.p k z - D.p k x|
    · exact .inr (.inr (.inr (.inl ((D.cuts_angle hT _ _ _).mpr ⟨hx,he,h1⟩))))
    by_cases h2 : T < |D.p k y - D.p k z|
    · exact .inr (.inr (.inr (.inr ((D.cuts_angle hT _ _ _).mpr ⟨he,hy,h2⟩))))
    have h3 : D.p k y ≠ D.p k z := by intro e; rw [e] at hxy; contradiction
    have h4 : D.p k x ≠ D.p k z := by intro e; rw [e] at hxy; contradiction
    by_cases hr : 2*D.m < |D.p k x - D.p k z|
    · exact .inr (.inl (ha k ⟨hx,hy,he,by omega,hr,h3⟩))
    · refine .inr (.inr (.inl (hb k ⟨hy,hx,he,?_,?_,h4⟩)))
      · rw [abs_sub_comm]; omega
      · simp only [Int.abs_eq_natAbs] at hr hxy ⊢; omega
  have hh := Finset.card_le_card sub
  let s := D.cuts T x z ∪ D.cuts T z y
  have hu : s.card ≤ (D.cuts T x z).card + (D.cuts T z y).card := Finset.card_union_le _ _
  have h1 := Finset.card_insert_le b s
  have h2 := Finset.card_insert_le a (insert b s)
  have h3 := Finset.card_insert_le i (insert a (insert b s))
  unfold count; dsimp [s] at *; omega

theorem count_exact {T : ℤ} (hT : 4 * D.m ≤ T) (x y : X) (i : I)
    (hx : x ≠ D.v i) (hy : y ≠ D.v i) (large : 4 * D.m < |D.p i y - D.p i x|) :
    D.count T x y = D.count T x (D.v i) + D.count T (D.v i) y +
      (if T < |D.p i y - D.p i x| then 1 else 0) := by
  classical
  have pair (k : I) (h : k ≠ i) :
      (D.cost x (D.v i) k = 0 ∨ D.cost (D.v i) y k = 0) := by
    have hv := D.inj.ne h.symm
    have hm := D.pos
    by_cases ht : D.m < |D.p i x - D.p i (D.v k)|
    · left; have hp := D.shadow i k h.symm x hx ht
      simp [cost,hp,hm.le]
    · right; have hp := D.shadow i k h.symm y hy (by
        simp only [Int.abs_eq_natAbs] at ht large ⊢; omega)
      simp [cost,hp,hm.le]
  have hd : Disjoint (D.cuts T x (D.v i)) (D.cuts T (D.v i) y) := by
    rw [Finset.disjoint_left]
    intro k h h'
    have ne : k ≠ i := by rintro rfl; simp [D.cuts_angle hT] at h
    rw [D.cuts_iff hT] at h h'
    have := pair k ne; omega
  have he : (D.cuts T x y).erase i = D.cuts T x (D.v i) ∪ D.cuts T (D.v i) y := by
    ext k
    by_cases h : k = i
    · subst k; simp [D.cuts_angle hT]
    rw [Finset.mem_erase, Finset.mem_union, D.cuts_iff hT, D.cuts_iff hT, D.cuts_iff hT,
        D.segment x y i k h hx hy large]
    rw [and_iff_right h]
    have := pair k h; omega
  have hh := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd] at hh
  unfold count
  split
  · have hi := (D.cuts_angle hT x y i).mpr ⟨hx, hy, by assumption⟩
    rw [Finset.card_erase_of_mem hi] at hh
    have := Finset.card_pos.mpr ⟨i,hi⟩; omega
  · have hi : i ∉ D.cuts T x y := by rw [D.cuts_angle hT]; tauto
    rw [Finset.erase_eq_of_notMem hi] at hh; omega

end Projection

namespace Peak
variable {G : Type} [Group G] {c : G} {S : Set G} (d : Peak c S) (r : G)

inductive Leads : G → Prop where
  | done : Leads r
  | step {x y : G} : d.edge x y → d.ht y < d.ht x → Leads y → Leads x

def Sink (x : G) := ∀ y, d.edge x y → d.ht x < d.ht y

variable (hr : d.Sink r)
include hr in
theorem lateral (n : ℕ) : ∀ {x y : G}, d.ht x < n → d.ht y < n →
    d.edge x y → d.Leads r x → d.Leads r y := by
  induction n with
  | zero => intro x y hx; omega
  | succ n ih =>
    intro x y hx hy hxy h
    rcases lt_or_gt_of_ne (d.strict hxy) with hlt | hlt
    · exact Leads.step (d.symm hxy) hlt h
    cases h with
    | done => exact (hlt.not_gt (hr _ hxy)).elim
    | @step _ z hxz hz hd =>
      rcases d.peak hxz hxy hz hlt with rfl | ⟨t, hzt, hty, ht⟩
      · exact hd
      · exact ih (by omega) (by omega) hty (ih (by omega) (by omega) hzt hd)

include hr in
theorem unique_sink {x : G} (hx : d.Sink x) (hk : x / r ∈ Subgroup.normalClosure S) : x = r := by
  have aux : ∀ w ∈ Subgroup.normalClosure S, ∀ z, d.Leads r z ↔ d.Leads r (w * z) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hw
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      intro z
      have h := d.adjacent a ha g z
      exact ⟨d.lateral r hr (d.ht z + d.ht (g * a * g⁻¹ * z) + 1) (by omega) (by omega) h,
        d.lateral r hr (d.ht z + d.ht (g * a * g⁻¹ * z) + 1) (by omega) (by omega) (d.symm h)⟩
    | one => simp
    | mul a b _ _ ia ib => intro z; rw [mul_assoc]; exact (ib z).trans (ia _)
    | inv a _ ia => intro z; simpa using (ia (a⁻¹ * z)).symm
  have hh : d.Leads r x := by simpa using (aux _ hk r).mp Leads.done
  cases hh with
  | done => rfl
  | step he hl _ => exact (hl.not_gt (hx _ he)).elim

end Peak

def twist (b g : B) (k : ℤ) := g * b ^ k * g⁻¹

def toll (M a : ℤ) : ℤ := if M < |a| then 1 else 0

/-- Costs for the folding argument; the count is of projections above a threshold. -/
structure Plane {b : B} (D : Line b) where
  A : Axes b
  invariant : A.Invariant
  cnt : ℤ → B → B → ℤ
  nn : ∀ T x y, 0 ≤ cnt T x y
  sym : ∀ T x y, cnt T x y = cnt T y x
  zero : ∀ T, A.c ≤ T → ∀ x y, cnt T x y = 0 ↔ ∀ g, |A.p g y - A.p g x| ≤ T
  sub : ∀ T, A.c ≤ T → ∀ x y z, cnt T x y ≤ cnt T x z + cnt T z y + 3
  cut : ∀ T, A.c ≤ T → ∀ g x y k, A.c < |A.p g y - A.p g x| →
      cnt T x (twist b g k * y) ≤ cnt T x y + 3 ∧
      (A.c < |A.p g y - A.p g x + k| →
        cnt T x (twist b g k * y) + toll T (A.p g y - A.p g x) =
          cnt T x y + toll T (A.p g y - A.p g x + k))
  move : ∀ g x y k, A.c < |A.p g y - A.p g x| →
    D.L (x⁻¹ * (twist b g k * y)) ≤ D.L (x⁻¹*y) - |A.p g y - A.p g x| +
      |A.p g y - A.p g x + k| + A.c
  thin : ∀ T, 4*A.c < T → ∀ x y z, cnt T x z = 0 →
      D.L (x⁻¹*y) + D.L (y⁻¹*z) ≤ D.L (x⁻¹*z) + T → cnt T x y ≤ 1

namespace Plane
variable {b : B} {D : Line b} (P : Plane D)

theorem normal_unique {H : Type} [Group H] {q : B →* H} {n : ℕ}
    (hn : 30 * P.A.c < n) (ho : Odd n) (hk : q.ker = Subgroup.normalClosure {b ^ n})
    {x y : B} (hx : ∀ g, 2 * |P.A.p g x - P.A.p g 1| ≤ n)
    (hy : ∀ g, 2 * |P.A.p g y - P.A.p g 1| ≤ n) (he : q x = q y) : x = y := by
  let d : Peak (1 : B) {b ^ n} := liftHeight (MonoidHom.id B)
    (fun g h t => by change g = 1 at h; rw [h]; exact Commute.one_left t)
    b 1 (b ^ n) rfl n rfl ((Commute.refl _).pow_right n) (P.A.height n hn ho) _
    (by rintro s hs; exact ⟨1, by simpa using (show s = b ^ n from hs)⟩)
  have sn (z : B) (h : ∀ g, 2*|P.A.p g z - P.A.p g 1| ≤ n) : d.Sink z := by
    rintro _ ⟨g, e, rfl⟩
    rcases P.A.compare g z n e hn ho with h1 | h1
    · have h2 := h g
      have h3 := h1.2
      cases e <;> simp only [Axes.jump, Bool.false_eq_true, ite_false, ite_true,
        Int.abs_eq_natAbs] at h2 h3 <;> omega
    · exact h1
  exact d.unique_sink y (sn _ hy) (sn _ hx)
    (by rw [← hk, MonoidHom.mem_ker, map_div, div_eq_one, he])

end Plane

namespace Line.Controlled
variable {b : B} {D : Line b} {A : Gate b} (h : D.Controlled A)
include h in
theorem swing (u v : B) (k : ℤ) (a : ℤ)
    (ha : |a - (A.p v - A.p u)| ≤ 8 * (A.m : ℤ)) (hb : 88 * (A.m : ℤ) < |a|) :
    D.L (u⁻¹ * (b ^ k * v)) ≤ D.L (u⁻¹*v) - |a| + |a+k| + 88*(A.m : ℤ) := by
  let s := b ^ (-A.p u) * u
  let t := b ^ (-A.p u) * v
  have hs : A.p s = 0 := by unfold s; rw [A.shift]; omega
  have ht : A.p t = A.p v - A.p u := by unfold t; rw [A.shift]; omega
  have lo := h.split s t hs (by
    rw [ht]; simp only [Int.abs_eq_natAbs] at ha hb; omega)
  have hu := D.tri s⁻¹ (b ^ k * t)
  rw [D.inv] at hu
  have he := (h.linear t k).2
  have hh : |a| - |a+k| ≤ |A.p t| - |k+A.p t| + 16 * A.m := by
    rw [ht]; simp only [Int.abs_eq_natAbs] at ha ⊢; omega
  have hc : b ^ k * t = b ^ (-A.p u) * (b ^ k * v) := by
    unfold t; rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm k]
  have ht' : s⁻¹*t = u⁻¹*v := by simp [s,t,mul_assoc]
  have hs' : s⁻¹*(b ^ k * t) = u⁻¹*(b^k*v) := by rw [hc]; simp [s,mul_assoc]
  rw [ht'] at lo; rw [hs'] at hu; omega
end Line.Controlled

namespace Frame
variable {b : B} (F : Frame b)

def turns (T : ℤ) (x y : B) := F.D.count T (F.pt x) (F.pt y)

theorem turn_zero (all : Function.Surjective F.idx) {T : ℤ} (ht : F.axes.c ≤ T) (x y : B) :
    F.turns T x y = 0 ↔ ∀ g, |F.axes.p g y - F.axes.p g x| ≤ T := by
  unfold turns
  rw [F.D.count_zero ht]
  constructor
  · exact fun h g => h _ (F.disj x (F.idx g)) (F.disj y _)
  · intro h i _ _; obtain ⟨g,rfl⟩ := all i; exact h g

theorem turn_sub {T : ℤ} (ht : F.axes.c ≤ T) (x y z : B) :
    F.turns T x y ≤ F.turns T x z + F.turns T z y + 3 :=
  F.D.count_le ht _ _ _ (F.idx 1) (fun k he => (F.disj z k he).elim)

theorem turn_cut {T : ℤ} (ht : F.axes.c ≤ T) (g x y : B) (k : ℤ)
    (ha : F.axes.c < |F.axes.p g y - F.axes.p g x|) :
    F.turns T x (twist b g k * y) ≤ F.turns T x y + 3 ∧
    (F.axes.c < |F.axes.p g y - F.axes.p g x + k| →
      F.turns T x (twist b g k * y) + toll T (F.axes.p g y - F.axes.p g x) =
        F.turns T x y + toll T (F.axes.p g y - F.axes.p g x + k)) := by
  let i := F.idx g
  let z := F.D.v i
  let w := twist b g k * y
  have hcnt : F.D.count T z (F.pt w) = F.D.count T z (F.pt y) := by
    rw [F.D.count_swap, F.D.count_swap _ z]
    unfold Projection.count
    congr 1
    obtain ⟨σ,hσ⟩ := F.lateral g k
    symm
    apply Finset.card_equiv σ
    intro j
    rw [F.D.cuts_iff ht, F.D.cuts_iff ht, show F.D.cost (F.pt w) z (σ j) = _ from hσ y j]
  have hold : F.turns T x y = F.D.count T (F.pt x) z + F.D.count T z (F.pt y) +
      toll T (F.axes.p g y - F.axes.p g x) :=
    F.D.count_exact ht _ _ i (F.disj x _) (F.disj y _) ha
  have he : F.D.p i (F.pt w) - F.D.p i (F.pt x) = F.axes.p g y - F.axes.p g x + k := by
    change F.axes.p g (g * b ^ k * g⁻¹ * y) - F.axes.p g x = _
    rw [F.axes.shift]; omega
  constructor
  · have hu : F.turns T x w ≤ F.D.count T (F.pt x) z + F.D.count T z (F.pt w) + 3 :=
      F.D.count_le ht _ _ z i (fun _ h => (F.D.inj h).symm)
    rw [hcnt] at hu
    change F.turns T x w ≤ _
    unfold toll at hold; split at hold <;> omega
  · intro hh
    have hl : 4*F.D.m < |F.D.p i (F.pt w) - F.D.p i (F.pt x)| := by rw [he]; exact hh
    have hn := F.D.count_exact ht _ _ i (F.disj x _) (F.disj w _) hl
    rw [he] at hn
    change F.turns T x w = F.D.count T (F.pt x) z + F.D.count T z (F.pt w) +
      toll T (F.axes.p g y - F.axes.p g x + k) at hn
    rw [hcnt] at hn
    change F.turns T x w + _ = _
    omega

theorem turn_thin {D : Line b} (all : Function.Surjective F.idx)
    (move : ∀ g x y k, F.axes.c < |F.axes.p g y - F.axes.p g x| →
      D.L (x⁻¹ * (twist b g k * y)) ≤ D.L (x⁻¹ * y) - |F.axes.p g y - F.axes.p g x| +
        |F.axes.p g y - F.axes.p g x + k| + F.axes.c)
    (T : ℤ) (ht : 4 * F.axes.c < T) (x y z : B) (hx : F.turns T x z = 0)
    (hl : D.L (x⁻¹ * y) + D.L (y⁻¹ * z) ≤ D.L (x⁻¹ * z) + T) : F.turns T x y ≤ 1 := by
  have hc := F.axes.hc
  have ht' : F.axes.c ≤ T := by omega
  have penalty (i : F.I) (hi : i ∈ F.D.cuts T (F.pt x) (F.pt y)) :
      F.D.penalty (F.pt x) (F.pt z) (F.pt y) i := by
    obtain ⟨g, rfl⟩ := all i
    have hh : T < |F.axes.p g y - F.axes.p g x| := ((F.D.cuts_angle ht' _ _ _).mp hi).2.2
    have hsmall := (F.turn_zero all ht' x z).mp hx g
    have hlarge : F.axes.c < |F.axes.p g z - F.axes.p g x| := by
      by_contra! h
      let k := F.axes.p g x - F.axes.p g y
      let w := twist b g k * y
      have h1 := move g x y k (by omega)
      have h2 := move g z y k (by simp only [Int.abs_eq_natAbs] at h hh ⊢; omega)
      have h3 := D.tri (x⁻¹*w) (z⁻¹*w)⁻¹
      rw [D.inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h3
      have he : D.L (z⁻¹*y) = D.L (y⁻¹*z) := by rw [← D.inv (z⁻¹*y), mul_inv_rev, inv_inv]
      rw [he] at h2
      dsimp [w] at h3
      unfold k at h1 h2 h3
      simp only [Int.abs_eq_natAbs] at h1 h2 hh h; omega
    refine ⟨F.disj x _, F.disj z _, F.disj y _, hlarge, ?_, ?_⟩
    · rw [abs_sub_comm]
      have he : 4*F.D.m = F.axes.c := rfl
      change 2*F.D.m < |F.axes.p g y - F.axes.p g x|
      omega
    · change F.axes.p g z ≠ F.axes.p g y
      intro e; rw [e] at hsmall; omega
  unfold turns Projection.count
  exact_mod_cast Finset.card_le_one.mpr (fun i hi j hj =>
    F.D.unique_penalty _ _ _ i j (penalty i hi) (penalty j hj))

end Frame

theorem Line.has_plane {b : B} (D : Line b) : Nonempty (Plane D) := by
  obtain ⟨A,h⟩ := D.controlled
  obtain ⟨R⟩ := A.frame.P.admits
  let F := A.frame.strong R
  have all : Function.Surjective F.idx := fun i => ⟨i.val, A.line_val i⟩
  have move (g x y : B) (k : ℤ) (ha : F.axes.c < |F.axes.p g y - F.axes.p g x|) :
      D.L (x⁻¹ * (twist b g k * y)) ≤ D.L (x⁻¹*y) - |F.axes.p g y - F.axes.p g x| +
        |F.axes.p g y - F.axes.p g x + k| + F.axes.c := by
    let t := (A.line g).val⁻¹
    have delta (z : B) : (F.axes.p g z - A.p (t * z)).natAbs ≤ 4 * A.m :=
      R.close _ _ (A.frame.disj z (A.frame.idx g))
    have tx : t * twist b g k = b ^ k * t := by
      change (g * b ^ A.p g⁻¹)⁻¹ * (g * b ^ k * g⁻¹) = b ^ k * (g * b ^ A.p g⁻¹)⁻¹
      rw [mul_inv_rev, mul_assoc _ g⁻¹, mul_assoc g (b^k), inv_mul_cancel_left, ← zpow_neg,
        ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm k]
    have hc : F.axes.c = 88 * (A.m : ℤ) := by
      change 4 * (22 * (A.m : ℤ)) = _; omega
    rw [hc] at ha ⊢
    have ht := h.swing (t*x) (t*y) k _ (by
      have := delta x; have := delta y; rw [Int.abs_eq_natAbs]; omega) ha
    rw [← mul_assoc (b^k), ← tx] at ht
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using ht
  exact ⟨F.axes, A.frame.invariant R, F.turns,
    fun T x y => F.D.count_nn _ _ _, fun T x y => F.D.count_swap _ _ _,
    fun _ ht => F.turn_zero all ht, fun _ ht => F.turn_sub ht,
    fun _ ht => F.turn_cut ht, move, F.turn_thin all move⟩

structure Folding {b : B} {D : Line b} (P : Plane D) {H : Type} [Group H] (q : B →* H) where
  n : ℕ
  r : ℤ
  half : (n:ℤ) = 2*r + 1
  large : 100 * P.A.c < r
  ker : q.ker = Subgroup.normalClosure {b ^ n}
  surj : Function.Surjective q

namespace Folding
variable {b : B} {D : Line b} {P : Plane D} {H : Type} [Group H]
  {q : B →* H} (S : Folding P q)

theorem level : P.A.c ≤ S.r := by have := S.large; have := P.A.hc; omega

theorem rot (g : B) (k : ℤ) (hk : (S.n : ℤ) ∣ k) (y : B) :
    q (twist b g k * y) = q y := by
  have hq : q (b ^ S.n) = 1 := MonoidHom.mem_ker.mp (by
    rw [S.ker]; exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  simp only [twist, map_mul, map_inv, Line.kills hq hk, mul_one, mul_inv_cancel, one_mul]

theorem angle {g x y : B} {k : ℤ} :
    P.A.p g (twist b g k * y) - P.A.p g x = P.A.p g y - P.A.p g x + k := by
  rw [twist, P.A.shift]; omega

theorem choose_step (a : ℤ) (ha : S.r < |a|) :
    ∃ k : ℤ, (S.n : ℤ) ∣ k ∧ |k| = (S.n : ℤ) ∧ |a+k| < |a| ∧
      (|a| ≤ (S.n : ℤ) → |a+k| = (S.n : ℤ) - |a|) := by
  have := S.half
  rcases le_or_gt 0 a with h | h
  · refine ⟨-S.n, by simp, by simp, ?_⟩
    rw [abs_of_nonneg h] at *; simp only [Int.abs_eq_natAbs]; omega
  · refine ⟨S.n, dvd_refl _, by simp, ?_⟩
    rw [abs_of_neg h] at *; simp only [Int.abs_eq_natAbs]; omega

def score (x y : B) : ℤ := D.L (x⁻¹ * y) + (2*P.A.c) * P.cnt S.r x y

theorem better (x y g : B) (h : S.r < |P.A.p g y - P.A.p g x|) :
    ∃ y', q y' = q y ∧ S.score x y' < S.score x y := by
  let a := P.A.p g y - P.A.p g x
  have hc := P.A.hc
  have hr := S.large
  have hn := S.half
  have ha : S.r < |a| := h
  obtain ⟨j,hj,he⟩ := Line.centered (q := q) (b := b) (n := S.n)
    (MonoidHom.mem_ker.mp (by
      rw [S.ker]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)))
    (by omega) a
  let k := j - a
  let w := twist b g k * y
  have hk : a+k = j := by unfold k; omega
  have hq : q (b ^ k) = 1 := by
    rw [show k = j - a from rfl, zpow_sub, map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨w, by simp only [w, twist, map_mul, hq, map_inv, mul_one, mul_inv_cancel, one_mul], ?_⟩
  have hu : D.L (x⁻¹*w) ≤ D.L (x⁻¹*y) - |a| + |a+k| + P.A.c :=
    P.move g x y k (S.level.trans_lt h)
  have hv := P.cut S.r S.level g x y k (S.level.trans_lt h)
  have h1 : P.cnt S.r x w ≤ P.cnt S.r x y + 3 := hv.1
  rw [hk] at hu
  unfold score
  by_cases hl : P.A.c < |j|
  · have hh : P.cnt S.r x w + toll S.r a = P.cnt S.r x y + toll S.r (a+k) :=
      hv.2 (show P.A.c < |a+k| by rw [hk]; exact hl)
    rw [hk, toll, ite_eq_left ha, toll, ite_eq_right (by omega)] at hh
    have heq : P.cnt S.r x y = P.cnt S.r x w + 1 := by omega
    rw [heq, mul_add, mul_one]; omega
  · have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*P.A.c by omega)
    rw [mul_add] at h2; omega

def candidates (t : H) (i : ℤ) : Prop := ∃ x y, q (x⁻¹*y) = t ∧ S.score x y = i

theorem least (t : H) : ∃ i, S.candidates t i ∧ ∀ j, S.candidates t j → i ≤ j := by
  obtain ⟨x,rfl⟩ := S.surj t
  apply Int.exists_least_of_bdd
  · refine ⟨0, ?_⟩
    rintro _ ⟨a,d,_,rfl⟩
    exact add_nonneg (D.nn _) (mul_nonneg (by have := P.A.hc; omega) (P.nn _ _ _))
  · exact ⟨_, 1, x, by simp, rfl⟩

def len (t : H) : ℤ := (S.least t).choose

theorem upper (x y : B) : S.len (q (x⁻¹ * y)) ≤ S.score x y :=
  (S.least _).choose_spec.2 _ ⟨x,y,rfl,rfl⟩

theorem standard (x y : B) (h : P.cnt S.r x y = 0) :
    ∀ g, 2 * |P.A.p g (x⁻¹*y) - P.A.p g 1| ≤ S.n := by
  intro g
  have he := P.invariant x g (x⁻¹*y)
  rw [mul_inv_cancel_left] at he
  rw [← he]
  have := (P.zero _ S.level x y).mp h (x*g); have := S.half; omega

theorem representative (t : H) : ∃ x, q x = t ∧ P.cnt S.r 1 x = 0 ∧ S.len t = D.L x := by
  obtain ⟨a,y,ht,he⟩ := (S.least t).choose_spec.1
  have h : P.cnt S.r a y = 0 := by
    rw [P.zero _ S.level]
    intro g
    by_contra! hg
    obtain ⟨z,hz,hl⟩ := S.better a y g hg
    have hh : S.len t ≤ S.score a z := (S.least t).choose_spec.2 _
      ⟨a,z,by rw [map_mul,hz,← map_mul,ht],rfl⟩
    exact hl.not_ge (he.symm ▸ hh)
  refine ⟨a⁻¹*y, ht, ?_, ?_⟩
  · rw [P.zero _ S.level]
    intro g
    have := S.standard a y h g; have := S.half; omega
  · change S.score a y = S.len t at he
    simpa [score,h] using he.symm

theorem exact_len (x y : B) (h : P.cnt S.r x y = 0) :
    S.len (q (x⁻¹*y)) = D.L (x⁻¹*y) := by
  obtain ⟨a,ha,hz,hl⟩ := S.representative (q (x⁻¹*y))
  have hb := S.standard 1 a hz
  rw [inv_one, one_mul] at hb
  have hn := S.half; have hc := S.large; have := P.A.hc
  have he := P.normal_unique (n := S.n) (by omega) ⟨S.r.toNat,by omega⟩ S.ker
    hb (S.standard _ _ h) ha
  exact hl.trans (congrArg D.L he)

theorem sym (x : H) : S.len x⁻¹ = S.len x := by
  obtain ⟨g,rfl,hz,hl⟩ := S.representative x
  have he := S.exact_len g 1 (by rwa [P.sym])
  rw [mul_one,map_inv,D.inv] at he
  exact he.trans hl.symm

theorem lower (j : ℕ) (x y : B) (hc : P.cnt S.r x y ≤ j)
    (hs : P.cnt ((S.n : ℤ) - 3 * P.A.c) x y = 0) :
    D.L (x⁻¹*y) ≤ S.len (q (x⁻¹*y)) + (j:ℤ) * (S.n + 2*P.A.c : ℤ) := by
  have hp := P.A.hc
  have hn := S.half
  have hr := S.large
  let T := (S.n:ℤ) - 3*P.A.c
  have hT : P.A.c ≤ T := by unfold T; omega
  induction j generalizing y with
  | zero =>
    have hz : P.cnt S.r x y = 0 := by have := P.nn S.r x y; omega
    rw [S.exact_len _ _ hz]; simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases hz : P.cnt S.r x y = 0
    · rw [S.exact_len _ _ hz]
      have := mul_nonneg (Int.natCast_nonneg j) (show (0:ℤ) ≤ S.n + 2*P.A.c by omega)
      omega
    rw [P.zero S.r S.level] at hz
    push Not at hz
    obtain ⟨g,hg⟩ := hz
    let a := P.A.p g y - P.A.p g x
    have ha : S.r < |a| := hg
    have hb : |a| ≤ T := (P.zero T hT x y).mp hs g
    have hT' : T = (S.n:ℤ) - 3*P.A.c := rfl
    obtain ⟨k,hk,_,_,he⟩ := S.choose_step a ha
    have hd := he (by omega)
    let w := twist b g k * y
    have res : P.A.c < |a+k| := by omega
    have hcut (U : ℤ) (hu : P.A.c ≤ U) :
        P.cnt U x w + toll U a = P.cnt U x y + toll U (a+k) :=
      (P.cut U hu g x y k (S.level.trans_lt hg)).2 res
    have h1 := hcut S.r S.level
    have h2 := hcut T hT
    rw [toll, ite_eq_left ha, toll, ite_eq_right (by omega)] at h1
    rw [toll, ite_eq_right hb.not_gt, toll, ite_eq_right (by omega)] at h2
    have hz' : P.cnt T x w = 0 := by rw [← add_zero (P.cnt T x w), h2, hs, add_zero]
    have hind := ih w (by omega) hz'
    have hqw : q (x⁻¹*w) = q (x⁻¹*y) := by rw [map_mul, S.rot g k hk, ← map_mul]
    rw [hqw] at hind
    have angle' : P.A.p g w - P.A.p g x = a+k := angle
    have hrev := P.move g x w (-k) (by rw [angle']; exact res)
    have rev : twist b g (-k) * w = y := by
      have inv : twist b g (-k) = (twist b g k)⁻¹ := by simp [twist, mul_assoc]
      rw [inv]; exact inv_mul_cancel_left _ _
    rw [rev, angle', add_neg_cancel_right] at hrev
    omega

/-- Two normalized rays either form a short pair, or they run across opposite
ends of a single fundamental interval. Rotating the second ray once brings
those ends together; the residual angle is nonzero since the exponent is odd. -/
theorem hinge (x y : B) (hx : P.cnt S.r 1 x = 0) (hy : P.cnt S.r 1 y = 0) :
    ∃ w, q w = q y ∧ P.cnt S.r 1 w ≤ 1 ∧ D.L w ≤ D.L y + 7*P.A.c ∧
      P.cnt ((S.n:ℤ) - 3*P.A.c) x w = 0 := by
  have hp := P.A.hc
  have hn := S.half
  have hr := S.large
  let T := (S.n:ℤ) - 3*P.A.c
  have hT : P.A.c ≤ T := by unfold T; omega
  have hT' : T = (S.n:ℤ) - 3*P.A.c := rfl
  by_cases hz : P.cnt T x y = 0
  · exact ⟨y, rfl, by omega, by omega, hz⟩
  rw [P.zero T hT] at hz
  push Not at hz
  obtain ⟨g,hg⟩ := hz
  have h1 := (P.zero _ S.level 1 x).mp hx g
  have h2 := (P.zero _ S.level 1 y).mp hy g
  let a := P.A.p g y - P.A.p g x
  have ha : T < |a| := hg
  have hb : |a| ≤ 2*S.r := by
    unfold a; simp only [Int.abs_eq_natAbs] at h1 h2 ⊢; omega
  obtain ⟨k,hk,hkabs,_,he⟩ := S.choose_step a (by omega)
  have hd := he (by omega)
  let w := twist b g k * y
  have ew : P.A.p g w = P.A.p g y + k := P.A.shift _ _ _
  have hw : S.r - 3*P.A.c ≤ |P.A.p g w - P.A.p g 1| ∧
      |P.A.p g w - P.A.p g 1| ≤ S.r + 3*P.A.c ∧
      S.r - 3*P.A.c ≤ |P.A.p g x - P.A.p g 1| ∧
      S.r - 3*P.A.c ≤ |P.A.p g y - P.A.p g 1| := by
    unfold a at ha hd hb
    rw [ew]
    simp only [Int.abs_eq_natAbs] at hkabs ha hd hb h1 h2 ⊢; omega
  have hcnt (U : ℤ) (hu : P.A.c ≤ U) :
      P.cnt U 1 w + toll U (P.A.p g y - P.A.p g 1) =
        P.cnt U 1 y + toll U (P.A.p g w - P.A.p g 1) := by
    rw [ew, add_sub_right_comm]
    apply (P.cut U hu g 1 y k (by omega)).2
    rw [← add_sub_right_comm, ← ew]; omega
  have hu := hcnt S.r S.level
  have hv := hcnt (S.r + 3*P.A.c) (by omega)
  have hn' : P.cnt (S.r + 3*P.A.c) 1 y = 0 := by
    rw [P.zero _ (by omega)]
    intro j; have := (P.zero _ S.level 1 y).mp hy j; omega
  rw [hn', toll, ite_eq_right (by omega), toll, ite_eq_right (by omega)] at hv
  refine ⟨w, S.rot g k hk y, ?_, ?_, ?_⟩
  · unfold toll at hu; split_ifs at hu <;> omega
  · have hm := P.move g 1 y k (by omega)
    have hww : P.A.p g y - P.A.p g 1 + k = P.A.p g w - P.A.p g 1 := by rw [ew]; omega
    rw [inv_one, one_mul, one_mul, hww] at hm
    change D.L w ≤ _ at hm
    omega
  · change P.cnt T x w = 0
    rw [P.zero T hT]
    intro j
    by_contra! hj
    have hjx := (P.zero _ S.level 1 x).mp hx j
    have hjw := (P.zero (S.r + 3*P.A.c) (by omega) 1 w).mp (by omega) j
    have hgj : P.A.p g w ≠ P.A.p g x ∧ |P.A.p g w - P.A.p g x| ≤ 3*P.A.c := by
      have ht : P.A.p g w - P.A.p g x = a + k := angle
      rw [ht]
      constructor
      · intro e; rw [e, sub_self] at ht; rw [← ht, abs_zero] at hd; omega
      · omega
    have hdif : ¬ ∃ l : ℤ, g = j * b^l := by
      intro heq
      have hr1 := P.A.same g j heq w
      have hr2 := P.A.same g j heq x
      simp only [Int.abs_eq_natAbs] at hgj hj; omega
    have hsep : 2*P.A.c < |P.A.p j w - P.A.p j 1| ∧
        2*P.A.c < |P.A.p j x - P.A.p j 1| := by
      simp only [Int.abs_eq_natAbs] at hjx hjw hj ⊢; omega
    have f : P.A.p g 1 ≠ P.A.foot g j := by
      intro h0
      have hx' := P.A.shadow g j hdif x (by rw [← h0]; omega)
      have hw' := P.A.shadow g j hdif w (by rw [← h0]; omega)
      rw [hx',hw',sub_self,abs_zero] at hj; omega
    have ordered (z : B) (ha' : 2*P.A.c < |P.A.p g z - P.A.p g 1|)
        (hb' : 2*P.A.c < |P.A.p j z - P.A.p j 1|) : P.A.p g z = P.A.foot g j :=
      ((P.A.ordered g j z hdif ha' hb').resolve_right (fun h => f h.2)).1
    exact hgj.1 ((ordered w (by omega) hsep.1).trans (ordered x (by omega) hsep.2).symm)

theorem small_count (x y : B) (h : P.cnt S.r x y ≤ 5) :
    S.len ((q x)⁻¹ * q y) ≤ D.L (x⁻¹*y) + 10*P.A.c := by
  have h' := S.upper x y
  rw [map_mul, map_inv, score] at h'
  have hp := P.A.hc
  have he := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ 2*P.A.c)
  omega

theorem lift_side (x : B) (hx : P.cnt S.r 1 x = 0) (y : H) :
    ∃ w, q w = y ∧ P.cnt S.r 1 w ≤ 1 ∧ D.L w ≤ S.len y + 7*P.A.c ∧
      D.L (x⁻¹*w) ≤ S.len ((q x)⁻¹ * y) + 4 * ((S.n:ℤ) + 2*P.A.c) := by
  obtain ⟨a, ha, hz, he⟩ := S.representative y
  obtain ⟨w,hw,hc,hl,hb⟩ := S.hinge x a hx hz
  have hm := P.sub S.r S.level x w 1
  rw [P.sym _ x 1] at hm
  have hd := S.lower 4 x w (by omega) hb
  rw [map_mul, map_inv, hw, ha] at hd
  exact ⟨w, hw.trans ha, hc, by omega, by simpa using hd⟩

theorem four (x y z : H) : S.len x + S.len (y⁻¹*z) ≤
    max (S.len y + S.len (x⁻¹*z)) (S.len z + S.len (x⁻¹*y)) +
      (4*(S.n:ℤ) + 25*P.A.c + D.c) := by
  obtain ⟨a,ha,hx,hl⟩ := S.representative x
  obtain ⟨u,hu,h1,h2,h3⟩ := S.lift_side a hx y
  obtain ⟨v,hv,h4,h5,h6⟩ := S.lift_side a hx z
  have hm := P.sub S.r S.level u v 1
  rw [P.sym _ u 1] at hm
  have he := S.small_count u v (by omega)
  rw [hu,hv] at he
  rw [ha] at h3 h6
  have h := D.four u (u⁻¹*a) (a⁻¹*v)
  rw [mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left,
      ← D.inv (u⁻¹*a), mul_inv_rev, inv_inv] at h
  omega

theorem triangle (x y : H) : S.len (x*y) ≤ S.len x + S.len y + 10*P.A.c := by
  obtain ⟨a,ha,h1,h2⟩ := S.representative x⁻¹
  obtain ⟨v,hv,h3,h4⟩ := S.representative y
  have hm := P.sub S.r S.level a v 1
  rw [P.sym _ a 1] at hm
  have he := S.small_count a v (by omega)
  rw [ha,inv_inv,hv] at he
  rw [S.sym] at h2
  have h := D.tri a⁻¹ v
  rw [D.inv] at h; omega

theorem build (e : ℤ) (he : 0 ≤ e) (hsmall : 2 * e ≤ S.r)
    (hseg : ∀ (x : B) (t : ℤ), 0 ≤ t → t ≤ D.L x →
      ∃ y, D.L y ≤ t + e ∧ D.L (y⁻¹ * x) ≤ D.L x - t + e) : Nonempty (Road H) := by
  have hp := P.A.hc
  have hl := S.large
  have hc := D.pos
  refine ⟨⟨fun x => S.len x + 10*P.A.c, 4*(S.n:ℤ) + 25*P.A.c + D.c,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d
    apply ((D.proper d).image q).subset
    intro x hx
    obtain ⟨u,hu,_,ht⟩ := S.representative x
    change S.len x + 10*P.A.c ≤ d at hx
    exact ⟨u, show D.L u ≤ d by omega, hu⟩
  · intro x; obtain ⟨u,_,_,ht⟩ := S.representative x; have := D.nn u; omega
  · intro x; rw [S.sym]
  · intro x y; have := S.triangle x y; omega
  · intro x y z
    have ht := S.four (x*y) x (x*y*z)
    rw [inv_mul_cancel_left, mul_assoc, inv_mul_cancel_left, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one, S.sym y, ← mul_assoc x y z] at ht
    omega
  · refine ⟨e + 30*P.A.c, by omega, ?_⟩
    intro x t ht hs
    change t ≤ S.len x + 10*P.A.c at hs
    change ∃ y, S.len y + 10*P.A.c ≤ t + (e + 30*P.A.c) ∧
      S.len (y⁻¹*x) + 10*P.A.c ≤ S.len x + 10*P.A.c - t + (e + 30*P.A.c)
    obtain ⟨u,hu,hz,hu'⟩ := S.representative x
    let k := min t (D.L u)
    have h0 := D.nn u
    obtain ⟨v,h1,h2⟩ := hseg u k (by unfold k; omega) (min_le_right _ _)
    have h3 := P.thin S.r (by omega) 1 v u hz (by rw [inv_one, one_mul, one_mul]; omega)
    have h4 := P.thin S.r (by omega) u v 1 (by rwa [P.sym]) (by
      rw [mul_one, mul_one, D.inv, D.inv, ← D.inv (u⁻¹*v), mul_inv_rev, inv_inv]; omega)
    rw [P.sym _ u v] at h4
    have h5 := S.small_count 1 v (by omega)
    rw [map_one, inv_one, one_mul, inv_one, one_mul] at h5
    have h6 := S.small_count v u (by omega)
    rw [hu] at h6
    unfold k at h1 h2
    exact ⟨q v, by omega, by omega⟩

end Folding
end

/-- Two metric assertions, independent of the central extension and the presentation. -/
def RootGeometry : Prop := ∀ (B : Type) [Group B], Nonempty (Road B) → Tame B →
    ∀ x : B, ¬IsOfFinOrder x → ∃ b : B, (∃ j : ℤ, x = b ^ j) ∧ ∃ D : Line b, HasSegments D.L

def QuotientGeometry : Prop := ∀ (B : Type) [Group B] (b : B) (D : Line b), HasSegments D.L →
    ∃ M : ℕ, ∀ n : ℕ, M < n → Odd n → ∀ (H : Type) [Group H] (q : B →* H),
      Function.Surjective q → q.ker = Subgroup.normalClosure {b ^ n} → Nonempty (Road H)

end Geometry

namespace Initial

noncomputable def len (x : Q) : ℤ := match act x none with
  | none => 0
  | some (_, _, l) => (l.length : ℤ) + 1

theorem len_word (i : Bool) (l : List Bool) : len (word i l) = (l.length : ℤ) := by
  unfold len; rw [run]; cases l <;> simp [stack]

theorem len_one : len 1 = 0 := len_word true []

theorem next_append (i : Bool) (l r : List Bool) : next i (l ++ r) = next (next i l) r := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => exact ih (!i)

theorem inv_letter (i s : Bool) : (letter i s)⁻¹ = letter i (!s) := by
  apply inv_eq_of_mul_eq_one_right
  cases s
  · simpa [letter, pow_succ] using cube i
  · simpa [letter, pow_succ'] using cube i

theorem rev_word (i : Bool) (l : List Bool) :
    ∃ j r, (word i l)⁻¹ = word j r ∧ r.length = l.length ∧ next j r = !i := by
  induction l generalizing i with
  | nil => exact ⟨!i, [], by simp [word, next]⟩
  | cons s l ih =>
    obtain ⟨j, r, he, hl, hn⟩ := ih (!i)
    simp only [Bool.not_not] at hn
    exact ⟨j, r ++ [!s], by simp [append, next_append, word, next, he, hl, hn, inv_letter]⟩

theorem len_inv (x : Q) : len x⁻¹ = len x := by
  obtain ⟨i, l, rfl⟩ := expression x
  obtain ⟨j, r, he, hl, _⟩ := rev_word i l
  rw [he, len_word, len_word, hl]

theorem len_letter (i s : Bool) (x : Q) : len (letter i s * x) ≤ 1 + len x := by
  obtain ⟨j, l, rfl⟩ := expression x
  rw [len_word]
  cases l with
  | nil => rw [show letter i s * word j [] = word i [s] from rfl, len_word]; simp
  | cons t l =>
    by_cases h : i = j
    · subst j
      obtain ⟨u, hu, he⟩ := fuse i s t
      rw [word, ← mul_assoc, he]
      cases u with
      | nil => simp [word, len_word]; omega
      | cons a r =>
        have hr : r = [] := by simpa using hu
        subst r
        rw [show word i [a] * word (!i) l = word i (a::l) by simp [word], len_word]
        simp only [List.length_cons]; omega
    · have he : j = !i := by cases j <;> cases i <;> simp_all
      subst j
      rw [show letter i s * word (!i) (t::l) = word i (s::t::l) from rfl, len_word]
      simp; omega

theorem len_tri (x y : Q) : len (x*y) ≤ len x + len y := by
  obtain ⟨i, l, rfl⟩ := expression x
  induction l generalizing i with
  | nil => simp [word, len_one]
  | cons s l ih =>
    have hh := ih (!i)
    rw [len_word] at hh
    rw [len_word, word, mul_assoc]
    have := len_letter i s (word (!i) l * y)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

theorem cross (i : Bool) (l r : List Bool) :
    len ((word i l)⁻¹ * word (!i) r) = len (word i l) + len (word (!i) r) := by
  obtain ⟨j, t, he, hl, hn⟩ := rev_word i l
  rw [he, ← hn, ← append, len_word, len_word, len_word, List.length_append, hl, Nat.cast_add]

noncomputable def gain (x y : Q) := len x + len y - len (x⁻¹ * y)

theorem shared (i s : Bool) (l : List Bool) (y : Q) (h : 1 < gain (word i (s::l)) y) :
    ∃ r, y = word i (s::r) := by
  obtain ⟨j, r, rfl⟩ := expression y
  unfold gain at h
  by_cases e : j = i
  · subst j
    cases r with
    | nil => rw [show word i [] = 1 from rfl, len_one, mul_one, len_inv] at h; omega
    | cons t r =>
      by_cases est : s = t
      · subst t; exact ⟨r, rfl⟩
      have eq : (letter i s)⁻¹ * letter i t = letter i s := by
        rw [inv_letter]; cases s <;> cases t <;> try contradiction
        · rfl
        · change gen i ^ 2 * gen i ^ 2 = gen i
          rw [← pow_add, show 2 + 2 = (3+1 : ℕ) from rfl, pow_succ, cube, one_mul]
      have hl : len ((word i (s :: l))⁻¹ * word i (t :: r)) =
          len (word (!i) l) + len (word i (s :: r)) := by
        change len ((letter i s * word (!i) l)⁻¹ * (letter i t * word (!i) r)) = _
        rw [mul_inv_rev, mul_assoc, ← mul_assoc (letter i s)⁻¹, eq]
        have hc : len ((word (!i) l)⁻¹ * word i (s :: r)) =
            len (word (!i) l) + len (word i (s :: r)) := by
          simpa using cross (!i) l (s::r)
        exact hc
      rw [hl] at h
      simp only [len_word, List.length_cons, Nat.cast_add, Nat.cast_one] at h; omega
  · have hj : j = !i := by cases j <;> cases i <;> simp_all
    subst j; rw [cross] at h; omega

theorem tree (x y z : Q) : min (gain x y) (gain x z) ≤ gain y z + 1 := by
  have nn : 0 ≤ gain y z := by unfold gain; have := len_tri y⁻¹ z; rw [len_inv] at this; omega
  obtain ⟨i, l, rfl⟩ := expression x
  induction l generalizing i y z with
  | nil => simp [word, gain, len_one] at *; omega
  | cons s l ih =>
    by_cases hx : 1 < min (gain (word i (s::l)) y) (gain (word i (s::l)) z)
    · obtain ⟨t, rfl⟩ := shared _ _ _ y (lt_min_iff.mp hx).1
      obtain ⟨r, rfl⟩ := shared _ _ _ z (lt_min_iff.mp hx).2
      have step (a b : List Bool) : gain (word i (s::a)) (word i (s::b)) =
          gain (word (!i) a) (word (!i) b) + 2 := by
        unfold gain
        simp only [len_word, List.length_cons, Nat.cast_add, Nat.cast_one]
        simp only [word, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        omega
      rw [step, step, step]
      have h0 : 0 ≤ gain (word (!i) t) (word (!i) r) := by
        unfold gain; have h := len_tri (word (!i) t)⁻¹ (word (!i) r); rw [len_inv] at h; omega
      have := ih (i := !i) (y := word (!i) t) (z := word (!i) r) h0
      omega
    · omega

noncomputable def road : Road Q where
  L := len
  c := 1
  pos := by decide
  proper := by
    intro d
    apply ((Set.finite_univ (α := Bool)).biUnion fun i _ =>
      (List.finite_length_le Bool d.toNat).image (word i)).subset
    intro g hg
    obtain ⟨i,l,rfl⟩ := expression g
    change len (word i l) ≤ d at hg
    rw [len_word] at hg
    exact Set.mem_iUnion₂.mpr ⟨i, Set.mem_univ _, l, show l.length ≤ d.toNat by omega, rfl⟩
  nn := by intro x; obtain ⟨i,l,rfl⟩ := expression x; rw [len_word]; omega
  inv := len_inv
  tri := len_tri
  four := by
    intro x y z
    have h := tree (y*z) x⁻¹ y
    unfold gain at h
    rw [len_inv x, ← len_inv ((y*z)⁻¹ * x⁻¹), mul_inv_rev, inv_inv, inv_inv, ← mul_assoc,
      mul_inv_rev y z, mul_assoc z⁻¹, inv_mul_cancel, mul_one, len_inv z] at h
    omega
  seg := by
    refine ⟨0, le_rfl, ?_⟩
    intro x t ht hs
    obtain ⟨i,l,rfl⟩ := expression x
    rw [len_word] at hs
    refine ⟨word i (l.take t.toNat), ?_, ?_⟩
    · rw [len_word, List.length_take]; omega
    · have h := append i (l.take t.toNat) (l.drop t.toNat)
      rw [List.take_append_drop] at h
      rw [len_word, h, inv_mul_cancel_left, len_word, List.length_drop]; omega

end Initial

theorem persist_of_geometry (init : Nonempty (Road (Base seed))) (root : RootGeometry)
    (quot : QuotientGeometry) : PersistentLines := by
  refine ⟨fun R => Nonempty (Road (Base R)) ∧ Tame (Base R), ⟨init, Initial.tame⟩, ?_⟩
  rintro R ⟨hr, ht⟩ _ w hw
  obtain ⟨b, hj, D, hd⟩ := root _ hr ht _ hw
  obtain ⟨a, rfl⟩ := pi_surj R b
  obtain ⟨M,hM⟩ := quot _ _ D hd
  obtain ⟨K,hK⟩ := D.tame_quotient ht
  refine ⟨a, hj, ⟨D⟩, ?_⟩
  intro m
  let n := 6 * (M + K + m) + 3
  have ho : Odd n := ⟨3*(M+K+m)+1, by unfold n; omega⟩
  obtain ⟨q, hs, hk, _⟩ := fill_quotient R a n
  exact ⟨n, by unfold n; omega, ⟨2*(M+K+m)+1, by unfold n; omega⟩, ho,
    hM n (by unfold n; omega) ho _ q hs hk, hK n (by unfold n; omega) ho q hs hk⟩

theorem line_filling_of_persistence (h : PersistentLines) : LineFilling := by
  obtain ⟨P, hs, hp⟩ := h
  refine ⟨fun R => P R ∧ Classified R ∧ Closed R, ⟨hs, Initial.classified, ?_⟩, ?_⟩
  · rintro a n ⟨h, b, hb⟩ d hd
    exact ⟨h, b, hb.trans hd⟩
  · rintro R ⟨hR, hcl, hc⟩ hv w
    by_cases hw : IsOfFinOrder (π R w)
    · exact Or.inl (classified_handles hcl hc w hw)
    obtain ⟨a, ha, ⟨L⟩, hfill⟩ := hp R hR hv w hw
    obtain ⟨M, hM⟩ := fill_classifies hcl a L
    refine Or.inr ⟨a, ha, ⟨L⟩, ?_⟩
    intro m
    obtain ⟨n, hn, h3, ho, ht⟩ := hfill (max m M)
    refine ⟨n, by omega, h3, ho, ht, hM n (by omega) ho, ?_⟩
    rintro b j (hb | hb) d hd
    · exact Or.inl (hc _ _ hb _ hd)
    · exact Or.inr ⟨hb.1, IsConj.trans hb.2 hd⟩

/-- The uncharged, single-period filling problem. -/
theorem filling_exists (line_filling : LineFilling) : ∃ P : Table → Prop, P seed ∧
    ∀ R, P R → Valid R → ∀ w, Handles R w ∨ ∃ a n, 3 ∣ n ∧ 0 < n ∧
      (∃ j : ℤ, π R w = π R a ^ j) ∧ Nonempty (Height (π R a) n) ∧ P (fill R a n) := by
  obtain ⟨P, hs, h⟩ := line_filling
  refine ⟨P, hs, ?_⟩
  intro R hr hv w
  rcases h R hr hv w with hw | ⟨a, ha, ⟨L⟩, hk⟩
  · exact Or.inl hw
  obtain ⟨D⟩ := L.gate
  obtain ⟨F₀⟩ := D.frame.exists_frame
  let A := F₀.axes
  obtain ⟨n, hn, h3, ho, ht⟩ := hk (30 * A.c.toNat)
  exact Or.inr ⟨a, n, h3, by omega, ha, ⟨A.height n (by omega) ho⟩, ht⟩

theorem periods_exist (h : LineFilling) : ∃ R : Table, Good R := by
  obtain ⟨P, hs, hn⟩ := filling_exists h
  apply of_extension P hs
  intro R hp hv _ w
  rcases hn R hp hv w with hw | ⟨a, n, hd, hn, ⟨j, hj⟩, ⟨D⟩, ht⟩
  · exact ⟨R, hp, hv, step_self R, hw⟩
  refine ⟨fill R a n, ht, ?_, fill_step R a n D, a, n, Or.inr ⟨rfl, IsConj.refl _⟩, j, ?_⟩
  · intro b m hb
    rcases hb with h | h
    · exact hv b m h
    · rw [show m = n from h.1]; exact ⟨hd, hn⟩
  · rw [← map_zpow] at hj
    have hw : w / a ^ j ∈ N R := QuotientGroup.eq_iff_div_mem.mp hj
    refine Subgroup.normalClosure_mono ?_ hw
    rintro _ ⟨b, m, h, rfl⟩
    exact ⟨b, m, Or.inl h, rfl⟩

theorem lift_word {R : Table} (h : Covers R) (x : E R) :
    ∃ a n, (a, n) ∈ R ∧ ∃ k : ℤ, x = q R (u a) ^ k := by
  obtain ⟨⟨w, c⟩, rfl⟩ := QuotientGroup.mk'_surjective (K R) x
  obtain ⟨a, n, ha, j, hj⟩ := h w
  rw [projected] at hj
  obtain ⟨⟨v, d⟩, hv, he⟩ := hj
  change v = w / a ^ j at he
  subst v
  let k : ℤ := (c / d).toAdd
  refine ⟨a, n, ha, j + (n : ℤ) * k, ?_⟩
  change q R (w, c) = _
  rw [zpow_add, zpow_mul, zpow_natCast, power ha, ← map_zpow, ← map_zpow, ← map_mul,
    ← div_eq_one, ← map_div, mem_iff]
  suffices (w, c) / (u a ^ j * z ^ k) = (w / a ^ j, d) by rw [this]; exact hv
  ext <;> simp [u, z, k]

theorem nonzero_power {R : Table} (h : Good R) (x : E R) (hx : x ≠ 1) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ k : ℤ, k ≠ 0 ∧ x ^ n = q R z ^ k := by
  obtain ⟨a, n, ha, k, rfl⟩ := lift_word h.covers x
  refine ⟨n, Int.natCast_ne_zero.mpr (h.exps a n ha).2.ne', k, ?_, ?_⟩
  · rintro rfl
    exact hx (zpow_zero _)
  · rw [← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, power ha]

theorem tf {R : Table} (h : Good R) : IsMulTorsionFree (E R) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro x hx ho
  obtain ⟨n, _, k, hk, he⟩ := nonzero_power h x hx
  obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.mp ho
  apply mul_ne_zero hk (Int.natCast_ne_zero.mpr hm.ne')
  apply h.balanced
  rw [← mem_iff, map_zpow, zpow_mul, ← he, ← zpow_mul, mul_comm n, zpow_mul,
    zpow_natCast, hm', one_zpow]

theorem common {R : Table} (h : Good R) (x y : E R) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ k l : ℤ, k ≠ 0 ∧ l ≠ 0 ∧ x ^ k = y ^ l := by
  obtain ⟨n, hn, k, hk, he⟩ := nonzero_power h x hx
  obtain ⟨m, hm, l, hl, hf⟩ := nonzero_power h y hy
  refine ⟨n*l, m*k, mul_ne_zero hn hl, mul_ne_zero hm hk, ?_⟩
  rw [zpow_mul, zpow_mul y, he, hf, ← zpow_mul, ← zpow_mul, mul_comm k]

noncomputable def parity : W →* Multiplicative (ZMod 3) :=
  (FreeGroup.lift (fun b : Bool => Multiplicative.ofAdd (if b then 1 else 0 : ZMod 3))).comp
    (MonoidHom.fst F C)

theorem distinct {R : Table} (h : Good R) :
    q R (u (FreeGroup.of true)) ≠ q R (u (FreeGroup.of false)) := by
  have sub : K R ≤ parity.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, n, ha, rfl⟩
    obtain ⟨s, rfl⟩ := (h.exps a n ha).1
    change parity (u a ^ (3 * s) / z) = 1
    rw [map_div, map_pow, pow_mul]
    have ht : parity (u a) ^ 3 = 1 := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul, show (3 : ZMod 3) = 0 from rfl]
    rw [ht]
    simp [parity, z]
  intro he
  rw [← div_eq_one, ← map_div, mem_iff] at he
  have eq := MonoidHom.mem_ker.mp (sub he)
  simp [parity, u] at eq

theorem refute {R : Table} (h : Good R) : ¬ commensurablePowersImpliesAbelian := by
  intro hs
  obtain ⟨n, ht, hf⟩ := h.letters
  have := tf h
  apply distinct h
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (h.exps _ _ ht).2.ne'
    (hs _ (tf h) (common h) _ _) ((power ht).trans (power hf).symm)

theorem refute_of_line_filling (h : LineFilling) : ¬ commensurablePowersImpliesAbelian := by
  obtain ⟨R, hR⟩ := periods_exist h
  exact refute hR

theorem roots : RootGeometry := by
  rintro B inst ⟨D⟩ ht x hx
  exact D.primitive ht hx

theorem quotient_road : QuotientGeometry := by
  rintro B inst b D ⟨e,he,hseg⟩
  obtain ⟨P⟩ := D.has_plane
  refine ⟨(200*P.A.c + 4*e + 5).toNat, ?_⟩
  intro n hn ho H inst' q hs hk
  obtain ⟨r, hr⟩ := ho
  let S : Folding P q := ⟨n, r, by omega, by omega, hk, hs⟩
  apply S.build e he _ hseg
  change 2*e ≤ (r:ℤ)
  have := P.A.hc
  omega

theorem persistent_lines : PersistentLines :=
  persist_of_geometry ⟨Initial.road⟩ roots quotient_road

theorem line_filling : LineFilling := line_filling_of_persistence persistent_lines

end Periods

/--
Resolved false: the Kourovka Archive answers 1.63(b) "Not necessarily", citing Adian (1971): some
non-abelian torsion-free group has `x^k = y^l` with nonzero `k`, `l` for any two nontrivial elements
`x`, `y`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63
(P. G. Kontorovich); resolution: S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971),
475-484, Kourovka Archive, Problem 1.63 (a) Yes, such groups do exist; (b) Not necessarily.
-/
public theorem commensurablePowersImpliesAbelian_refuted :
    ¬ commensurablePowersImpliesAbelian := by
  exact Periods.refute_of_line_filling Periods.line_filling

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted
