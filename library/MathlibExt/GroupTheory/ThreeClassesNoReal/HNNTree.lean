/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeClassesNoReal.Axes
public import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.List

/-!
# The tree of an HNN extension

Count stable letters in normal forms to metrize the left cosets of the base group. With a
malnormal source subgroup separated from the target, a nonidentity element fixing an oriented
edge has no other fixed edge at its initial vertex. This bounds the fixed subtree and controls
conjugacy in the base group. The countability proof uses the same normal form encoding as
`MathlibExt.GroupTheory.TorsionFreeThreeClassesIndexTwoKourovka11Problem42`.
-/

namespace MathlibExt.GroupTheory.ThreeClassesNoReal

open HNNExtension HNNExtension.NormalWord

variable {G : Type} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- The two subgroups have no conjugate nonidentity elements in common. -/
@[expose] public def Separated (A B : Subgroup G) : Prop :=
  ∀ ⦃x : G⦄, x ∈ A → x ≠ 1 → ∀ h : G, h * x * h⁻¹ ∉ B

namespace HNN

private abbrev E (φ : A ≃* B) := HNNExtension G A B φ
private abbrev V (φ : A ≃* B) := E φ ⧸ (of : G →* E φ).range
private abbrev root (φ : A ≃* B) : V φ := QuotientGroup.mk (1 : E φ)

private noncomputable def tr (G : Type) [Group G] (A B : Subgroup G) : TransversalPair G A B :=
  Classical.choice inferInstance

/-- An HNN extension of a countable group is countable. -/
public theorem countable [Countable G] (φ : A ≃* B) : Countable (HNNExtension G A B φ) := by
  let pack (w : NormalWord (tr G A B)) := (w.head, w.toList)
  have hi : Function.Injective pack := fun _ _ h ↦
    NormalWord.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact (hi.comp (NormalWord.equiv φ _).injective).countable

private noncomputable def word (x : HNNExtension G A B φ) : NormalWord (tr G A B) := x • empty
private noncomputable def len (x : HNNExtension G A B φ) : ℕ := (word x).toList.length

private lemma len_zero {x : E φ} : len x = 0 ↔ x ∈ (of : G →* E φ).range := by
  have h : (word x).prod φ = x := by simp [word]
  rw [len, List.length_eq_zero_iff]
  constructor
  · intro he
    exact ⟨(word x).head, by simpa only [ReducedWord.prod, he, List.map_nil, List.prod_nil,
      mul_one] using h⟩
  · exact fun hx ↦ HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ _ (h.symm ▸ hx)

private lemma len_base (b : G) (x : E φ) : len (of b * x) = len x := by
  simp [len, word, mul_smul, of_smul_eq_smul]

private def shorter (b : G) (u : ℤˣ) (x : HNNExtension G A B φ) : Prop :=
  b⁻¹ * (word x).head ∈ toSubgroup A B (-u) ∧
    (word x).toList.head?.map Prod.fst = some u

private abbrev letter (φ : A ≃* B) (b : G) (u : ℤˣ) : E φ := of b * t ^ (u : ℤ)

-- A step toward the normal form cancels its first stable letter. All other steps add one.
private lemma change_len (b : G) (u : ℤˣ) (x : E φ) :
    (shorter b u x ∧ len ((letter φ b u)⁻¹ * x) + 1 = len x) ∨
    (¬ shorter b u x ∧ len x + 1 = len ((letter φ b u)⁻¹ * x)) := by
  have he : word ((letter φ b u)⁻¹ * x) = unitsSMul φ (-u) (b⁻¹ • word x) := by
    simp only [word, letter, mul_inv_rev, ← map_inv, mul_smul, of_smul_eq_smul,
      ← t_pow_smul_eq_unitsSMul, Units.val_neg, zpow_neg]
  have hc : Cancels (-u) (b⁻¹ • word x) ↔ shorter b u x := by simp [Cancels, shorter]
  unfold len
  rw [he, unitsSMul]
  split_ifs with h
  · refine .inl ⟨hc.mp h, ?_⟩
    have aux (w : NormalWord (tr G A B)) (hw : Cancels (-u) w) :
        (unitsSMulWithCancel φ (-u) w hw).toList.length + 1 = w.toList.length := by
      cases w using consRecOn with
      | ofGroup => simp [Cancels] at hw
      | cons => simp [unitsSMulWithCancel]
    exact aux _ h
  · exact .inr ⟨mt hc.mpr h, rfl⟩

private lemma descend {x : E φ} (h : len x ≠ 0) :
    ∃ b u, len ((letter φ b u)⁻¹ * x) + 1 = len x := by
  obtain ⟨⟨u, c⟩, l, hl⟩ := List.exists_cons_of_ne_nil (show (word x).toList ≠ [] from
    fun e ↦ h (by simp [len, e]))
  have hs : shorter (word x).head u x := by simp [shorter, hl]
  exact ⟨_, _, ((change_len _ _ x).resolve_right (fun e ↦ e.1 hs)).2⟩

private lemma bounds (x y : E φ) : len (x * y) ≤ len x + len y ∧ len y ≤ len x + len (x * y) := by
  by_cases h : len x = 0
  · obtain ⟨b, rfl⟩ := len_zero.mp h
    simp [len_base, h]
  obtain ⟨b, u, h₁⟩ := descend h
  have ih := bounds ((letter φ b u)⁻¹ * x) y
  rw [mul_assoc] at ih
  rcases change_len b u (x * y) with ⟨_, he⟩ | ⟨_, he⟩ <;> constructor <;> omega
termination_by len x
decreasing_by exact Nat.lt_of_succ_le h₁.le

private lemma len_inv (x : E φ) : len x⁻¹ = len x := by
  have aux (y : E φ) : len y⁻¹ ≤ len y := by
    have h := (bounds y y⁻¹).2
    simpa only [mul_inv_cancel, len_zero.mpr (Subgroup.one_mem _), add_zero] using h
  exact le_antisymm (aux x) (by simpa using aux x⁻¹)

private lemma len_coset {x y : E φ} (h : (QuotientGroup.mk x : V φ) = QuotientGroup.mk y)
    (z : E φ) : len (x⁻¹ * z) = len (y⁻¹ * z) := by
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp h
  rw [← len_base b (y⁻¹ * z), hb, mul_assoc, mul_inv_cancel_left]

private lemma well_defined {x y z w : E φ}
    (h : (QuotientGroup.mk x : V φ) = QuotientGroup.mk y)
    (h' : (QuotientGroup.mk z : V φ) = QuotientGroup.mk w) :
    len (x⁻¹ * z) = len (y⁻¹ * w) := by
  rw [len_coset h, ← len_inv, mul_inv_rev, inv_inv, len_coset h', ← len_inv, mul_inv_rev,
    inv_inv]

private noncomputable def dist
    (x y : HNNExtension G A B φ ⧸ (of : G →* HNNExtension G A B φ).range) : ℕ :=
  len (x.out⁻¹ * y.out)

private lemma dist_mk (x y : E φ) : dist (QuotientGroup.mk x) (QuotientGroup.mk y : V φ) =
    len (x⁻¹ * y) := well_defined (Quotient.out_eq _) (Quotient.out_eq _)

private lemma dist_zero {x y : V φ} : dist x y = 0 ↔ x = y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  rw [dist_mk, len_zero, QuotientGroup.eq]

private lemma dist_symm (x y : V φ) : dist x y = dist y x := by
  unfold dist; rw [← len_inv, mul_inv_rev, inv_inv]

private lemma dist_triangle (x y z : V φ) : dist x z ≤ dist x y + dist y z := by
  simpa [dist, mul_assoc] using (bounds (x.out⁻¹ * y.out) (y.out⁻¹ * z.out)).1

private lemma iso (s : E φ) (x y : V φ) : dist (s • x) (s • y) = dist x y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change dist (QuotientGroup.mk (s * x)) (QuotientGroup.mk (s * y) : V φ) = _
  rw [dist_mk, dist_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private lemma at_root (s : E φ) : dist (root φ) (s • root φ) = len s := by
  change dist (QuotientGroup.mk (1 : E φ)) (QuotientGroup.mk (s * 1) : V φ) = _
  simp [dist_mk]

private lemma orbit (x : V φ) : ∃ s : E φ, s • root φ = x :=
  MulAction.exists_smul_eq _ _ _

private lemma fixes {s : E φ} : s • root φ = root φ ↔ s ∈ (of : G →* E φ).range := by
  rw [← MulAction.mem_stabilizer_iff, root, MulAction.stabilizer_quotient]

private lemma near (b : G) (u : ℤˣ) : len (letter φ b u) = 1 := by
  have h : len (1 : E φ) = 0 := len_zero.mpr (Subgroup.one_mem _)
  have he := change_len b u (1 : E φ)
  rw [mul_one, len_inv] at he
  omega

private lemma neighbor {s : E φ} (h : len s = 1) :
    ∃ b u, s • root φ = letter φ b u • root φ := by
  obtain ⟨b, u, he⟩ := descend (show len s ≠ 0 by omega)
  exact ⟨b, u, inv_smul_eq_iff.mp (by rw [← mul_smul, fixes, ← len_zero]; omega)⟩

private lemma same {b c : G} {u : ℤˣ} (h : b⁻¹ * c ∈ toSubgroup A B (-u)) :
    letter φ b u • root φ = letter φ c u • root φ := by
  symm
  apply inv_smul_eq_iff.mp
  rw [← mul_smul, fixes, letter, letter, mul_inv_rev, mul_assoc, ← map_inv,
    ← mul_assoc (of _), ← map_mul, ← mul_assoc]
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨φ.symm ⟨_, h⟩, by simpa only [Units.val_one, zpow_one] using
      (equiv_symm_eq_conj (φ := φ) ⟨_, h⟩)⟩
  · rw [neg_neg] at h
    exact ⟨φ ⟨_, h⟩, by simpa using (equiv_eq_conj (φ := φ) ⟨_, h⟩)⟩

private lemma matching {b c : G} {u v : ℤˣ} {z : E φ}
    (h : len ((letter φ b u)⁻¹ * z) < len z)
    (h' : len ((letter φ c v)⁻¹ * z) < len z) :
    u = v ∧ b⁻¹ * c ∈ toSubgroup A B (-u) := by
  have hb := ((change_len b u z).resolve_right (fun e ↦ by omega)).1
  have hc := ((change_len c v z).resolve_right (fun e ↦ by omega)).1
  have eq := Option.some.inj (hb.2.symm.trans hc.2)
  subst v
  refine ⟨rfl, ?_⟩
  simpa [mul_assoc] using (toSubgroup A B (-u)).mul_mem hb.1
    ((toSubgroup A B (-u)).inv_mem hc.1)

private lemma coords (s : E φ) (x : V φ) : ∃ w : E φ, x = s • w • root φ := by
  obtain ⟨w, hw⟩ := orbit (s⁻¹ • x)
  exact ⟨w, by rw [hw, smul_inv_smul]⟩

private lemma relative (s z : E φ) : dist (s • root φ) (z • root φ) = len (s⁻¹ * z) := by
  rw [← iso s⁻¹, inv_smul_smul, ← mul_smul, at_root]

private lemma adjacent {s : E φ} {y : V φ} (he : dist (s • root φ) y = 1) :
    ∃ b u, y = s • letter φ b u • root φ := by
  obtain ⟨w, rfl⟩ := coords s y
  rw [iso, at_root] at he
  obtain ⟨b, u, h⟩ := neighbor he
  exact ⟨b, u, by rw [h]⟩

private noncomputable def tree (φ : A ≃* B) : TreeMetric (V φ) where
  d := dist
  zero := dist_zero
  symm := dist_symm
  triangle := dist_triangle
  step := by
    intro x y h z
    obtain ⟨s, rfl⟩ := orbit x
    obtain ⟨b, u, rfl⟩ := adjacent h
    obtain ⟨w, rfl⟩ := coords s z
    rw [iso, iso, at_root, relative]
    rcases change_len b u w with h' | h'
    · exact .inr h'.2
    · exact .inl h'.2
  down := by
    intro x z h
    obtain ⟨s, rfl⟩ := orbit x
    obtain ⟨w, rfl⟩ := coords s z
    rw [Ne, ← dist_zero, iso, at_root] at h
    obtain ⟨b, u, hb⟩ := descend h
    exact ⟨s • letter φ b u • root φ, by rw [iso, at_root, near], by
      rw [iso, iso, relative, at_root, hb]⟩
  unique := by
    intro x y w z hy hw h₁ h₂
    obtain ⟨s, rfl⟩ := orbit x
    obtain ⟨b, u, rfl⟩ := adjacent hy
    obtain ⟨c, v, rfl⟩ := adjacent hw
    obtain ⟨a, rfl⟩ := coords s z
    rw [iso, iso, relative, at_root] at h₁ h₂
    obtain ⟨rfl, hh⟩ := matching h₁ h₂
    rw [same hh]

private lemma equal_letters {b c : G} {u v : ℤˣ}
    (h : letter φ b u • root φ = letter φ c v • root φ) :
    u = v ∧ b⁻¹ * c ∈ toSubgroup A B (-u) := by
  apply matching (z := letter φ c v)
  · rw [← relative, h, dist_zero.mpr rfl, near]; decide
  · rw [← relative, dist_zero.mpr rfl, near]; decide

private def edge (x y : V φ) : Prop :=
  ∃ s : E φ, x = s • root φ ∧ y = s • (t : E φ)⁻¹ • root φ

private lemma branches {s : E φ} {y : V φ} (he : dist (s • root φ) y = 1) :
    edge (s • root φ) y ∨ edge y (s • root φ) := by
  obtain ⟨b, u, rfl⟩ := adjacent he
  have hb : (of b : E φ) • root φ = root φ := fixes.mpr ⟨b, rfl⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact .inr ⟨s * of b * t, by simp [letter, mul_smul], by simp [mul_smul, hb]⟩
  · exact .inl ⟨s * of b, by rw [mul_smul, hb], by simp [letter, mul_smul]⟩

private lemma oriented {x y : V φ} (h : edge x y) : ¬ edge y x := by
  obtain ⟨s, rfl, rfl⟩ := h
  rintro ⟨w, h, hw⟩
  have hh : (s⁻¹ * w * t⁻¹) • root φ = root φ := by
    rw [mul_smul, mul_smul, ← hw, inv_smul_smul]
  obtain ⟨b, hb⟩ := fixes.mp hh
  have eq : letter φ b 1 • root φ = letter φ 1 (-1) • root φ := by
    simp only [letter, hb, map_one, one_mul, Units.val_one, Units.val_neg, zpow_neg, zpow_one,
      mul_smul, inv_smul_smul, ← h]
  exact (by decide : (1 : ℤˣ) ≠ -1) (equal_letters eq).1

private lemma edge_smul (g : E φ) {x y : V φ} (h : edge x y) : edge (g • x) (g • y) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨g * s, by rw [mul_smul], by rw [mul_smul]⟩

private lemma action (φ : A ≃* B) : (tree φ).Action (E φ) where
  isometry := iso
  noFlip := by
    intro g x he h
    obtain ⟨s, rfl⟩ := orbit x
    rcases branches he with e | e <;> exact oriented e (by simpa only [h] using edge_smul g e)

private lemma fixed_step {g : E φ} {x y : V φ} (hx : g • x = x) (hy : g • y = y)
    (hne : x ≠ y) : ∃ z, dist x z = 1 ∧ dist z y + 1 = dist x y ∧ g • z = z := by
  obtain ⟨z, hxz, hzy⟩ := (tree φ).down hne
  change dist x z = 1 at hxz
  change dist z y + 1 = dist x y at hzy
  have h : dist x (g • z) = 1 := by rw [← hx, iso, hxz]
  have h' : dist (g • z) y < dist x y := by
    have e : dist (g • z) y = dist z y := by simpa only [hy] using iso g z y
    omega
  exact ⟨z, hxz, hzy, (tree φ).unique h hxz h' (Nat.lt_of_succ_le hzy.le)⟩

private lemma base_edge {b c : G} {u : ℤˣ}
    (h : (of b : E φ) • letter φ c u • root φ = letter φ c u • root φ) :
    c⁻¹ * b * (c⁻¹)⁻¹ ∈ toSubgroup A B (-u) := by
  have e : letter φ c u • root φ = letter φ (b * c) u • root φ := by
    rw [← h]; simp only [letter, map_mul, mul_smul]
  simpa [mul_assoc] using (equal_letters e).2

private lemma transport {g s : E φ} {x : V φ} (h : g • s • x = s • x) :
    (s⁻¹ * g * s) • x = x := by rw [mul_smul, mul_smul, h, inv_smul_smul]

private lemma edge_dist {x y : V φ} (h : edge x y) : dist x y = 1 := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [iso, at_root]
  simpa [letter] using near (φ := φ) 1 (-1)

variable (hm : Malnormal A) (hs : Separated A B)

include hm hs in
private lemma leaf {g : E φ} (hg : g ≠ 1) {x y z : V φ}
    (hx : g • x = x) (hy : g • y = y) (hz : g • z = z)
    (he : edge x y) (hadj : dist x z = 1) : y = z := by
  obtain ⟨s, rfl, rfl⟩ := he
  obtain ⟨b, hb⟩ := fixes.mp (transport hx)
  have hb' : b ≠ 1 := by
    intro e
    rw [e, map_one] at hb
    exact hg (by simpa [mul_assoc] using congrArg (fun w ↦ s * w * s⁻¹) hb.symm)
  have h₁ := transport hy
  rw [← hb] at h₁
  have ha : b ∈ A := by
    have h := base_edge (φ := φ) (b := b) (c := 1) (u := -1) (by simpa [letter] using h₁)
    simpa using h
  obtain ⟨c, u, rfl⟩ := adjacent hadj
  have h₂ := transport hz
  rw [← hb] at h₂
  have hc := base_edge h₂
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact (hs ha hb' c⁻¹ hc).elim
  · rw [neg_neg] at hc
    have cm := A.inv_mem (hm ha hb' c⁻¹ hc)
    have e := same (φ := φ) (b := 1) (c := c) (u := -1) (by simpa using cm)
    rw [← e]; simp [letter]

private def Center (g : E φ) (x : V φ) : Prop :=
  g • x = x ∧ ∃ y, edge y x ∧ g • y = y

include hm hs in
private lemma toward_center {g : E φ} (hg : g ≠ 1) {x y : V φ}
    (hx : Center g x) (hy : g • y = y) (hne : x ≠ y) : edge y x := by
  obtain ⟨z, he, hd, hz⟩ := fixed_step hx.1 hy hne
  obtain ⟨w, hw, hw'⟩ := hx.2
  have ez : edge z x := by
    obtain ⟨s, rfl⟩ := orbit x
    refine (branches he).resolve_left fun e ↦ ?_
    have eq := leaf hm hs hg hx.1 hz hw' e ((dist_symm _ _).trans (edge_dist hw))
    exact oriented e (eq.symm ▸ hw : edge z (s • root φ))
  by_cases e : z = y
  · exact e ▸ ez
  obtain ⟨v, hv, hv', hf⟩ := fixed_step hz hy e
  have := leaf hm hs hg hz hx.1 hf ez hv
  subst v; omega

include hm hs in
private lemma bound (g : E φ) (x y : V φ) (hx : g • x = x) (hy : g • y = y)
    (hd : 3 ≤ dist x y) : g = 1 := by
  by_contra hg
  have hxy : x ≠ y := fun e ↦ by rw [dist_zero.mpr e] at hd; omega
  obtain ⟨z, he, hz, hf⟩ := fixed_step hx hy hxy
  have hzy : z ≠ y := fun e ↦ by rw [dist_zero.mpr e] at hz; omega
  obtain ⟨s, rfl⟩ := orbit x
  rcases branches he with e | e
  · have := edge_dist (toward_center hm hs hg ⟨hf, _, e, hx⟩ hy hzy)
    rw [dist_symm] at this; omega
  · have := edge_dist (toward_center hm hs hg ⟨hx, _, e, hf⟩ hy hxy)
    rw [dist_symm] at this; omega

private lemma center_base {b : G} (hb : b ∈ B) : Center (of b : E φ) (root φ) := by
  refine ⟨fixes.mpr ⟨b, rfl⟩, (t : E φ) • root φ, ⟨t, rfl, by rw [smul_inv_smul]⟩, ?_⟩
  rw [← mul_smul, of_mul_t (φ := φ) (⟨b, hb⟩ : B), mul_smul,
    fixes.mpr (show (of _ : E φ) ∈ of.range from ⟨_, rfl⟩)]

include hm hs in
/-- Conjugacy between nonidentity members of the target subgroup is reflected by the
base embedding if the source is malnormal and separated from the target. -/
public theorem reflect (φ : A ≃* B) {b c : G} (hb : b ∈ B) (hc : c ∈ B) (hn : c ≠ 1)
    (h : IsConj (of b : HNNExtension G A B φ) (of c)) : IsConj b c := by
  obtain ⟨s, h⟩ := isConj_iff.mp h
  have h₁ : Center (of c : E φ) (s • root φ) := by
    obtain ⟨hx, y, he, hy⟩ := center_base (φ := φ) hb
    rw [← h]
    exact ⟨by simp only [mul_smul, inv_smul_smul, hx], _, edge_smul s he, by
      simp only [mul_smul, inv_smul_smul, hy]⟩
  have h₂ := center_base (φ := φ) hc
  have h₃ := (map_ne_one_iff of (of_injective φ)).mpr hn
  have e : s • root φ = root φ := by
    by_contra he
    exact oriented (toward_center hm hs h₃ h₁ h₂.1 he)
      (toward_center hm hs h₃ h₂ h₁.1 (Ne.symm he))
  obtain ⟨d, rfl⟩ := fixes.mp e
  exact isConj_iff.mpr ⟨d, of_injective φ (by simpa only [map_mul, map_inv] using h)⟩

/-- A malnormal subgroup separated from both associated subgroups stays malnormal. -/
public theorem map_malnormal (φ : A ≃* B) {C : Subgroup G} (hm : Malnormal C)
    (ha : Separated C A) (hb : Separated C B) :
    Malnormal (C.map (of : G →* HNNExtension G A B φ)) := by
  rintro _ ⟨b, hbc, rfl⟩ hn s ⟨c, hc, he⟩
  have hn' : c ≠ 1 := fun e ↦ hn (by
    rw [e, map_one] at he
    simpa [mul_assoc] using congrArg (fun w ↦ s⁻¹ * w * s) he.symm)
  have h₁ : (of c : E φ) • s • root φ = s • root φ := by
    rw [he, mul_smul, mul_smul, inv_smul_smul, fixes.mpr (show (of b : E φ) ∈ of.range from
      ⟨b, rfl⟩)]
  have e : s • root φ = root φ := by
    by_contra h
    obtain ⟨z, hz, _, hf⟩ := fixed_step (fixes.mpr ⟨c, rfl⟩) h₁ (Ne.symm h)
    obtain ⟨w, rfl⟩ := orbit z
    rw [at_root] at hz
    obtain ⟨d, u, hd⟩ := neighbor hz
    rw [hd] at hf
    have hd' := base_edge hf
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact hb hc hn' d⁻¹ hd'
    · rw [neg_neg] at hd'; exact ha hc hn' d⁻¹ hd'
  obtain ⟨d, rfl⟩ := fixes.mp e
  have he' : c = d * b * d⁻¹ := of_injective φ (by simpa only [map_mul, map_inv] using he)
  exact ⟨d, hm hbc ((map_ne_one_iff of (of_injective φ)).mp hn) d (he' ▸ hc), rfl⟩

private lemma of_fixed {g : E φ} {x : V φ} (h : g • x = x) : ∃ b : G, IsConj g (of b) := by
  obtain ⟨s, rfl⟩ := orbit x
  obtain ⟨b, hb⟩ := fixes.mp (transport h)
  exact ⟨b, isConj_iff.mpr ⟨s⁻¹, by rw [inv_inv, hb]⟩⟩

/-- HNN extensions of torsion-free groups are torsion-free. -/
public theorem torsion (φ : A ≃* B) (hf : ∀ g : G, IsOfFinOrder g → g = 1)
    (g : HNNExtension G A B φ) (h : IsOfFinOrder g) : g = 1 := by
  obtain ⟨x, hx⟩ := (action φ).fixed_of_finite h
  obtain ⟨b, hb⟩ := of_fixed hx
  obtain ⟨s, hs⟩ := isConj_iff.mp hb
  have he : IsOfFinOrder (of b : E φ) := hs ▸ (MulAut.conj s).toMonoidHom.isOfFinOrder h
  rw [hf b ((of_injective φ).isOfFinOrder_iff.mp he), map_one] at hb
  exact isConj_one_left.mp hb

include hm hs in
/-- In a torsion-free HNN extension with malnormal source separated from the target, each
member is conjugate into the base or belongs to a malnormal cyclic subgroup. -/
public theorem classify (φ : A ≃* B) (hf : ∀ g : G, IsOfFinOrder g → g = 1)
    (g : HNNExtension G A B φ) :
    (∃ b : G, IsConj g (of b)) ∨ ∃ C : Subgroup (HNNExtension G A B φ),
      IsCyclic C ∧ Malnormal C ∧ g ∈ C := by
  by_cases h : ∃ x : V φ, g • x = x
  · exact .inl (of_fixed h.choose_spec)
  · exact .inr ((action φ).exists_malnormal (torsion φ hf) (bound hm hs) (not_exists.mp h))

end HNN
end MathlibExt.GroupTheory.ThreeClassesNoReal
