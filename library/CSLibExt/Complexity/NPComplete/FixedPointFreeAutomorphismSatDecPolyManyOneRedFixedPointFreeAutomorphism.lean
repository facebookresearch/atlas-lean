/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# SAT reduces to fixed-point-free automorphism

`satDec_polyManyOneRed_fixedPointFreeAutomorphism` reduces SAT through 3-colorability.
For each source vertex, four target vertices carry the labels in `ZMod 4`. For each source
edge, adjacency links each label pair to its two labels and their difference. The number of
pendant neighbors distinguishes the blocks. A proper coloring gives a translation that moves
every vertex. Conversely, the images of the zero labels yield a proper coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Label := ZMod 4
private abbrev Core (n : ℕ) :=
  (Fin n × Label) ⊕ ((Fin n × Fin n) × (Label ⊕ (Label × Label)))

private def base {n : ℕ} (u : Fin n) (a : Label) : Core n := .inl (u, a)
private def diff {n : ℕ} (u v : Fin n) (d : Label) : Core n := .inr ((u, v), .inl d)
private def tuple {n : ℕ} (u v : Fin n) (a b : Label) : Core n := .inr ((u, v), .inr (a, b))

private def tag {n : ℕ} : Core n → ℕ
  | .inl (u, _) => u
  | .inr ((u, v), .inl _) => n + 2 * (u.val * n + v.val)
  | .inr ((u, v), .inr _) => n + 2 * (u.val * n + v.val) + 1

private def levels (n : ℕ) : ℕ := n + 2 * (n * n) + 2

private lemma pairIndex_lt {n : ℕ} (u v : Fin n) : u.val * n + v.val < n * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt)
  rw [Nat.succ_mul] at h
  have := v.isLt
  omega

private lemma tag_bound {n : ℕ} (x : Core n) : tag x + 2 < levels n := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, d | ⟨a, b⟩⟩
  · have := u.isLt
    simp only [tag, levels]
    omega
  all_goals
    have := pairIndex_lt u v
    simp only [tag, levels]
    omega

private lemma pairIndex_inj {n : ℕ} {u v i j : Fin n}
    (h : u.val * n + v.val = i.val * n + j.val) : u = i ∧ v = j := by
  have hi := i.isLt
  have hv := v.isLt
  have hj := j.isLt
  have hu : u.val = i.val := by
    rcases lt_trichotomy u.val i.val with e | e | e
    · have hlt := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
      rw [Nat.succ_mul] at hlt
      omega
    · exact e
    · have hlt := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
      rw [Nat.succ_mul] at hlt
      omega
  refine ⟨Fin.ext hu, Fin.ext ?_⟩
  rw [hu] at h
  omega

private lemma tag_base {n : ℕ} {x : Core n} {u : Fin n}
    (h : tag x = tag (base u 0)) : ∃ a, x = base u a := by
  rcases x with ⟨w, a⟩ | ⟨⟨i, j⟩, d | ⟨a, b⟩⟩
  · exact ⟨a, congrArg (fun w => base w a) (Fin.ext h)⟩
  all_goals
    have := u.isLt
    simp only [base, tag] at h
    omega

private lemma tag_diff {n : ℕ} {x : Core n} {u v : Fin n}
    (h : tag x = tag (diff u v 0)) : ∃ d, x = diff u v d := by
  rcases x with ⟨w, a⟩ | ⟨⟨i, j⟩, d | ⟨a, b⟩⟩
  · have := w.isLt
    simp only [diff, tag] at h
    omega
  · simp only [diff, tag] at h
    obtain ⟨rfl, rfl⟩ := pairIndex_inj (by omega : i.val * n + j.val = u.val * n + v.val)
    exact ⟨d, rfl⟩
  · simp only [diff, tag] at h
    omega

private lemma tag_tuple {n : ℕ} {x : Core n} {u v : Fin n}
    (h : tag x = tag (tuple u v 0 0)) : ∃ a b, x = tuple u v a b := by
  rcases x with ⟨w, a⟩ | ⟨⟨i, j⟩, d | ⟨a, b⟩⟩
  · have := w.isLt
    simp only [tuple, tag] at h
    omega
  · simp only [tuple, tag] at h
    omega
  · simp only [tuple, tag] at h
    obtain ⟨rfl, rfl⟩ := pairIndex_inj (by omega : i.val * n + j.val = u.val * n + v.val)
    exact ⟨a, b, rfl⟩

private abbrev Vertex (n : ℕ) := Core n × Fin (levels n)

private def root {n : ℕ} (x : Core n) : Vertex n := (x, ⟨0, by unfold levels; omega⟩)

private def wire {n : ℕ} (H : Fin n → Fin n → Prop) : Core n → Core n → Prop
  | .inr ((u, v), .inr (a, b)), .inl (w, c) =>
      H u v ∧ ((w = u ∧ c = a) ∨ (w = v ∧ c = b))
  | .inr ((u, v), .inr (a, b)), .inr ((i, j), .inl d) =>
      H u v ∧ i = u ∧ j = v ∧ d = b - a
  | _, _ => False

private def arc {n : ℕ} (H : Fin n → Fin n → Prop) (x y : Vertex n) : Prop :=
  x.2 = (root x.1).2 ∧
    ((y.2 = (root y.1).2 ∧ wire H x.1 y.1) ∨
      (x.1 = y.1 ∧ 0 < y.2.val ∧ y.2.val ≤ tag x.1 + 2))

private lemma wire_asymm {n : ℕ} {H : Fin n → Fin n → Prop} {x y : Core n}
    (h : wire H x y) : ¬ wire H y x := by
  rcases x with ⟨i, a⟩ | ⟨⟨i, j⟩, d | ⟨a, b⟩⟩ <;>
    rcases y with ⟨u, c⟩ | ⟨⟨u, v⟩, e | ⟨c, f⟩⟩ <;>
    simp_all [wire]

private lemma arc_asymm {n : ℕ} {H : Fin n → Fin n → Prop} {x y : Vertex n}
    (h : arc H x y) : ¬ arc H y x := by
  rintro ⟨hy, hyx⟩
  rcases h.2 with hxy | hxy
  · rcases hyx with hyx | hyx
    · exact wire_asymm hxy.2 hyx.2
    · have h0 := congrArg Fin.val h.1
      exact (Nat.ne_of_gt hyx.2.1) h0
  · exact (Nat.ne_of_gt hxy.2.1) (congrArg Fin.val hy)

private def decorated {n : ℕ} (H : Fin n → Fin n → Prop) : SimpleGraph (Vertex n) :=
  SimpleGraph.fromRel (arc H)

private lemma decorated_adj {n : ℕ} {H : Fin n → Fin n → Prop} {x y : Vertex n} :
    (decorated H).Adj x y ↔ arc H x y ∨ arc H y x := by
  change x ≠ y ∧ (arc H x y ∨ arc H y x) ↔ _
  apply and_iff_right_of_imp
  rintro (h | h) rfl <;> exact arc_asymm h h

private lemma root_adj {n : ℕ} {H : Fin n → Fin n → Prop} {x y : Core n} :
    (decorated H).Adj (root x) (root y) ↔ wire H x y ∨ wire H y x := by
  simp [decorated_adj, arc, root]

-- A non-root vertex is either isolated or has its root as its unique neighbor.
private lemma nonroot_adj {n : ℕ} {H : Fin n → Fin n → Prop} {x y : Vertex n}
    (hx : x.2 ≠ (root x.1).2) :
    (decorated H).Adj x y ↔ y = root x.1 ∧ x.2.val ≤ tag x.1 + 2 := by
  have hp : 0 < x.2.val := Nat.pos_of_ne_zero (fun e => hx (Fin.ext e))
  rw [decorated_adj]
  simp only [arc, hx, false_and, false_or, hp, true_and]
  constructor
  · rintro ⟨hy, e, hl⟩
    exact ⟨Prod.ext e hy, by simpa [e] using hl⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨rfl, rfl, hl⟩

private def HasTwo {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

private lemma two_iff_root {n : ℕ} {H : Fin n → Fin n → Prop} {x : Vertex n} :
    HasTwo (decorated H) x ↔ x = root x.1 := by
  constructor
  · rintro ⟨y, z, hy, hz, hne⟩
    by_contra he
    have h₂ : x.2 ≠ (root x.1).2 := fun h => he (Prod.ext rfl h)
    exact hne (((nonroot_adj h₂).mp hy).1.trans ((nonroot_adj h₂).mp hz).1.symm)
  · intro hx
    let a : Fin (levels n) := ⟨1, by unfold levels; omega⟩
    let b : Fin (levels n) := ⟨2, lt_of_le_of_lt (by omega) (tag_bound x.1)⟩
    have ha : a ≠ (root x.1).2 := by intro h; cases congrArg Fin.val h
    have hb : b ≠ (root x.1).2 := by intro h; cases congrArg Fin.val h
    refine ⟨(x.1, a), (x.1, b), ?_, ?_, ?_⟩
    · exact ((nonroot_adj (x := (x.1, a)) ha).mpr ⟨hx, by change 1 ≤ _; omega⟩).symm
    · exact ((nonroot_adj (x := (x.1, b)) hb).mpr ⟨hx, by change 2 ≤ _; omega⟩).symm
    · intro h
      cases congrArg (fun v : Vertex n => v.2.val) h

private lemma two_iso {V : Type} {G : SimpleGraph V} (f : G ≃g G) (x : V) :
    HasTwo G (f x) ↔ HasTwo G x := by
  constructor
  · rintro ⟨y, z, hy, hz, hne⟩
    refine ⟨f.symm y, f.symm z, ?_, ?_, f.symm.injective.ne hne⟩
    · exact f.map_rel_iff.mp (by simpa using hy)
    · exact f.map_rel_iff.mp (by simpa using hz)
  · rintro ⟨y, z, hy, hz, hne⟩
    exact ⟨f y, f z, f.map_rel_iff.mpr hy, f.map_rel_iff.mpr hz, f.injective.ne hne⟩

private def Pendant {V : Type} (G : SimpleGraph V) (x : V) :=
  {y : V // G.Adj x y ∧ ¬HasTwo G y}

private def pendantEquiv {n : ℕ} (H : Fin n → Fin n → Prop) (x : Core n) :
    Fin (tag x + 2) ≃ Pendant (decorated H) (root x) where
  toFun j := by
    let k : Fin (levels n) := ⟨j.val + 1, lt_of_le_of_lt (by omega) (tag_bound x)⟩
    have hk : k ≠ (root x).2 := by
      intro e
      have he := congrArg Fin.val e
      change j.val + 1 = 0 at he
      omega
    refine ⟨(x, k), ((nonroot_adj (x := (x, k)) hk).mpr ⟨rfl, ?_⟩).symm, ?_⟩
    · change j.val + 1 ≤ tag x + 2
      exact j.isLt
    · exact fun h => hk (congrArg Prod.snd (two_iff_root.mp h))
  invFun y := by
    have hk : y.val.2 ≠ (root y.val.1).2 := fun h =>
      y.property.2 (two_iff_root.mpr (Prod.ext rfl h))
    obtain ⟨he, hl⟩ := (nonroot_adj hk).mp y.property.1.symm
    have he' : x = y.val.1 := congrArg Prod.fst he
    refine ⟨y.val.2.val - 1, ?_⟩
    rw [← he'] at hl
    omega
  left_inv j := by apply Fin.ext; change j.val + 1 - 1 = j.val; omega
  right_inv y := by
    have hk : y.val.2 ≠ (root y.val.1).2 := fun h =>
      y.property.2 (two_iff_root.mpr (Prod.ext rfl h))
    have hp : 0 < y.val.2.val := Nat.pos_of_ne_zero (fun e => hk (Fin.ext e))
    have he := congrArg Prod.fst ((nonroot_adj hk).mp y.property.1.symm).1
    apply Subtype.ext
    exact Prod.ext he (Fin.ext (show y.val.2.val - 1 + 1 = y.val.2.val by omega))

private lemma image_root {n : ℕ} {H : Fin n → Fin n → Prop}
    (f : decorated H ≃g decorated H) (x : Core n) :
    ∃ y, f (root x) = root y ∧ tag y = tag x := by
  let y := (f (root x)).1
  have hroot : f (root x) = root y :=
    two_iff_root.mp ((two_iso f _).mpr (two_iff_root.mpr rfl))
  refine ⟨y, hroot, ?_⟩
  let e : Pendant (decorated H) (root x) ≃ Pendant (decorated H) (f (root x)) :=
    f.toEquiv.subtypeEquiv fun z => by
      change (decorated H).Adj (root x) z ∧ ¬HasTwo (decorated H) z ↔
        (decorated H).Adj (f (root x)) (f z) ∧ ¬HasTwo (decorated H) (f z)
      rw [two_iso f, f.map_rel_iff]
  have he : Nat.card (Pendant (decorated H) (root x)) =
      Nat.card (Pendant (decorated H) (root y)) := hroot ▸ Nat.card_congr e
  rw [← Nat.card_congr (pendantEquiv H x), ← Nat.card_congr (pendantEquiv H y)] at he
  simp only [Nat.card_fin] at he
  omega

private def shift {n : ℕ} (c : Fin n → Label) (d : Fin n → Fin n → Label) :
    Core n → Core n
  | .inl (u, a) => base u (a + c u)
  | .inr ((u, v), .inl a) => diff u v (a + d u v)
  | .inr ((u, v), .inr (a, b)) => tuple u v (a + c u) (b + c v)

private lemma shift_inverse {n : ℕ} (c : Fin n → Label) (d : Fin n → Fin n → Label)
    (x : Core n) : shift (fun u => -c u) (fun u v => -d u v) (shift c d x) = x := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, a | ⟨a, b⟩⟩ <;>
    simp [shift, base, diff, tuple]

private lemma tag_shift {n : ℕ} (c : Fin n → Label) (d : Fin n → Fin n → Label)
    (x : Core n) : tag (shift c d x) = tag x := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, a | ⟨a, b⟩⟩ <;> rfl

private lemma wire_shift {n : ℕ} {H : Fin n → Fin n → Prop} {c : Fin n → Label}
    {d : Fin n → Fin n → Label} (hd : ∀ u v, H u v → d u v = c v - c u)
    (x y : Core n) : wire H (shift c d x) (shift c d y) ↔ wire H x y := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, a | ⟨a, b⟩⟩ <;>
    rcases y with ⟨w, e⟩ | ⟨⟨i, j⟩, e | ⟨e, f⟩⟩ <;>
    simp only [shift, base, diff, tuple, wire, iff_self]
  · apply and_congr_right
    intro _
    exact or_congr (and_congr_right fun h => by subst w; simp)
      (and_congr_right fun h => by subst w; simp)
  · apply and_congr_right
    intro h
    apply and_congr_right
    intro hi
    subst i
    apply and_congr_right
    intro hj
    subst j
    rw [hd u v h, show b + c v - (a + c u) = (b - a) + (c v - c u) by abel]
    simp

private lemma forward {n : ℕ} {H : Fin n → Fin n → Prop} {c : Fin n → Label}
    (hc : ∀ u, c u ≠ 0) (hp : ∀ u v, H u v → c u ≠ c v) :
    ∃ f : decorated H ≃g decorated H, ∀ x, f x ≠ x := by
  classical
  let d u v : Label := if H u v then c v - c u else 1
  have hd u v (h : H u v) : d u v = c v - c u := by simp [d, h]
  have hd₀ u v : d u v ≠ 0 := by
    by_cases h : H u v
    · rw [hd u v h, sub_ne_zero]
      exact (hp u v h).symm
    · simpa only [d, ite_eq_right h] using (by decide : (1 : Label) ≠ 0)
  let e : Core n ≃ Core n :=
    ⟨shift c d, shift (fun u => -c u) (fun u v => -d u v),
      shift_inverse c d, fun x => by
        simpa only [neg_neg] using shift_inverse (fun u => -c u) (fun u v => -d u v) x⟩
  let f : Vertex n ≃ Vertex n := e.prodCongr (Equiv.refl _)
  have harc (x y : Vertex n) : arc H (f x) (f y) ↔ arc H x y := by
    change arc H (shift c d x.1, x.2) (shift c d y.1, y.2) ↔ _
    have hinj : Function.Injective (shift c d) := e.injective
    simp only [arc, root, wire_shift hd, tag_shift, hinj.eq_iff]
  refine ⟨⟨f, fun {x y} => by simp only [decorated_adj, harc]⟩, ?_⟩
  rintro ⟨z, i⟩ hx
  have hs : shift c d z = z := congrArg Prod.fst hx
  rcases z with ⟨u, a⟩ | ⟨⟨u, v⟩, a | ⟨a, b⟩⟩
  · exact hc u (by simpa [shift, base] using hs)
  · exact hd₀ u v (by simpa [shift, diff] using hs)
  · have h : a + c u = a ∧ b + c v = b := by simpa [shift, tuple, Prod.ext_iff] using hs
    exact hc u (by simpa using h.1)

private lemma backward {n : ℕ} {H : Fin n → Fin n → Prop}
    (hne : ∀ u v, H u v → u ≠ v) (f : decorated H ≃g decorated H) (hf : ∀ x, f x ≠ x) :
    ∃ c : Fin n → Label, (∀ u, c u ≠ 0) ∧ ∀ u v, H u v → c u ≠ c v := by
  have hex (u : Fin n) : ∃ a, f (root (base u 0)) = root (base u a) := by
    obtain ⟨x, hx, ht⟩ := image_root f (base u 0)
    obtain ⟨a, rfl⟩ := tag_base ht
    exact ⟨a, hx⟩
  choose c hc using hex
  refine ⟨c, fun u h => hf _ ((hc u).trans (by rw [h])), ?_⟩
  intro u v h
  have huv := hne u v h
  obtain ⟨x, hx, ht⟩ := image_root f (tuple u v 0 0)
  obtain ⟨a, b, rfl⟩ := tag_tuple ht
  obtain ⟨y, hy, hs⟩ := image_root f (diff u v 0)
  obtain ⟨d, rfl⟩ := tag_diff hs
  have hu₀ : (decorated H).Adj (root (tuple u v 0 0)) (root (base u 0)) :=
    root_adj.mpr (Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩)
  have hv₀ : (decorated H).Adj (root (tuple u v 0 0)) (root (base v 0)) :=
    root_adj.mpr (Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩)
  have hd₀ : (decorated H).Adj (root (tuple u v 0 0)) (root (diff u v 0)) :=
    root_adj.mpr (Or.inl ⟨h, rfl, rfl, by simp⟩)
  have hu := f.map_rel_iff.mpr hu₀
  have hv := f.map_rel_iff.mpr hv₀
  have hd := f.map_rel_iff.mpr hd₀
  rw [hx, hc u, root_adj] at hu
  rw [hx, hc v, root_adj] at hv
  rw [hx, hy, root_adj] at hd
  have ha : c u = a := (show H u v ∧ c u = a by simpa [wire, tuple, base, huv] using hu).2
  have hb : c v = b := (show H u v ∧ c v = b by
    simpa [wire, tuple, base, Ne.symm huv] using hv).2
  have hdiff : d = b - a := (show H u v ∧ d = b - a by simpa [wire, tuple, diff] using hd).2
  intro he
  apply hf (root (diff u v 0))
  rw [hy, hdiff, ← ha, ← hb, he, sub_self]

private def asLabel (x : Fin 3) : Label := ⟨x.val + 1, by change x.val + 1 < 4; omega⟩

private lemma asLabel_ne (x : Fin 3) : asLabel x ≠ 0 := by
  intro h
  have e : x.val + 1 = 0 := congrArg ZMod.val h
  omega

private lemma asLabel_injective : Function.Injective asLabel := by
  intro x y h
  have e : x.val + 1 = y.val + 1 := congrArg ZMod.val h
  exact Fin.ext (by omega)

private def asColor (a : Label) : Fin 3 := ⟨a.val - 1, by
  have := ZMod.val_lt a
  omega⟩

private lemma asColor_inj {a b : Label} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : asColor a = asColor b) : a = b := by
  apply ZMod.val_injective 4
  have h₁ : a.val ≠ 0 := fun h => ha (ZMod.val_injective 4 (show a.val = (0 : Label).val from h))
  have h₂ : b.val ≠ 0 := fun h => hb (ZMod.val_injective 4 (show b.val = (0 : Label).val from h))
  have h : a.val - 1 = b.val - 1 := congrArg Fin.val e
  omega

/-! ### Numbering the vertices and listing the edges -/

private def coreCount (n : ℕ) := n * 4 + (n * n) * (4 + 4 * 4)
private def vertexCount (n : ℕ) := coreCount n * levels n

private def coreCode (n : ℕ) : Core n ≃ Fin (coreCount n) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv
      ((Equiv.sumCongr (Equiv.refl (Fin 4)) finProdFinEquiv).trans finSumFinEquiv)).trans
      finProdFinEquiv)).trans finSumFinEquiv

private def vertexCode (n : ℕ) : Vertex n ≃ Fin (vertexCount n) :=
  ((coreCode n).prodCongr (Equiv.refl _)).trans finProdFinEquiv

private def baseId (u a : ℕ) := u * 4 + a
private def diffId (n u v d : ℕ) := n * 4 + (u * n + v) * 20 + d
private def tupleId (n u v a b : ℕ) := n * 4 + (u * n + v) * 20 + (4 + (a * 4 + b))

private lemma code_base {n : ℕ} (u : Fin n) (a : Label) :
    (coreCode n (base u a)).val = baseId u.val a.val := by
  change a.val + 4 * u.val = u.val * 4 + a.val
  omega

private lemma code_diff {n : ℕ} (u v : Fin n) (d : Label) :
    (coreCode n (diff u v d)).val = diffId n u.val v.val d.val := by
  change n * 4 + (d.val + 20 * (v.val + n * u.val)) = _
  simp only [diffId, Nat.mul_comm n u.val]
  omega

private lemma code_tuple {n : ℕ} (u v : Fin n) (a b : Label) :
    (coreCode n (tuple u v a b)).val = tupleId n u.val v.val a.val b.val := by
  change n * 4 + ((4 + (b.val + 4 * a.val)) + 20 * (v.val + n * u.val)) = _
  simp only [tupleId, Nat.mul_comm n u.val]
  omega

private lemma code_vertex {n : ℕ} (x : Vertex n) :
    (vertexCode n x).val = (coreCode n x.1).val * levels n + x.2.val := by
  change x.2.val + levels n * (coreCode n x.1).val = _
  rw [Nat.mul_comm, Nat.add_comm]

private def leaf {n : ℕ} (x : Core n) (i : Fin (tag x + 2)) : Vertex n :=
  (x, ⟨i.val + 1, lt_of_le_of_lt i.isLt (tag_bound x)⟩)

private def wires {n : ℕ} (A : ℕ → ℕ → Bool) : Core n → List (Core n)
  | .inr ((u, v), .inr (a, b)) =>
      if A u.val v.val then [base u a, base v b, diff u v (b - a)] else []
  | _ => []

private lemma mem_wires {n : ℕ} (A : ℕ → ℕ → Bool) (x y : Core n) :
    y ∈ wires A x ↔ wire (fun u v => A u.val v.val = true) x y := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, d | ⟨a, b⟩⟩ <;>
    rcases y with ⟨w, c⟩ | ⟨⟨i, j⟩, e | ⟨c, f⟩⟩ <;>
    simp only [wires, wire, List.not_mem_nil, iff_self]
  all_goals
    split <;> rename_i h <;> simp [h, base, diff, Prod.ext_iff, and_assoc]

private lemma nodup_wires {n : ℕ} {A : ℕ → ℕ → Bool}
    (hA : ∀ u v, A u v = true → u < v) (x : Core n) :
    (wires A x).Nodup := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, d | ⟨a, b⟩⟩ <;> simp only [wires, List.nodup_nil]
  split
  · rename_i h
    have hne : u ≠ v := fun e => (Nat.ne_of_lt (hA _ _ h)) (congrArg Fin.val e)
    simp [base, diff, hne]
  · exact List.nodup_nil

private def outgoing {n : ℕ} (A : ℕ → ℕ → Bool) (x : Core n) : List (Vertex n) :=
  ((List.finRange (tag x + 2)).map (leaf x)) ++ (wires A x).map root

private lemma mem_outgoing {n : ℕ} {A : ℕ → ℕ → Bool} (x : Core n) (y : Vertex n) :
    y ∈ outgoing A x ↔ arc (fun u v => A u.val v.val = true) (root x) y := by
  rw [show arc (fun u v => A u.val v.val = true) (root x) y ↔
    (y.2 = (root y.1).2 ∧ wire (fun u v => A u.val v.val = true) x y.1) ∨
      (x = y.1 ∧ 0 < y.2.val ∧ y.2.val ≤ tag x + 2) from and_iff_right rfl]
  simp only [outgoing, List.mem_append, List.mem_map, List.mem_finRange, true_and, mem_wires]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact Or.inr ⟨rfl, Nat.zero_lt_succ _, i.isLt⟩
    · exact Or.inl ⟨rfl, hz⟩
  · rintro (⟨he, hw⟩ | ⟨he, hp, hl⟩)
    · exact Or.inr ⟨y.1, hw, Prod.ext rfl he.symm⟩
    · exact Or.inl ⟨⟨y.2.val - 1, by omega⟩, Prod.ext he (Fin.ext (by
        change y.2.val - 1 + 1 = y.2.val
        omega))⟩

private lemma nodup_outgoing {n : ℕ} {A : ℕ → ℕ → Bool}
    (hA : ∀ u v, A u v = true → u < v) (x : Core n) : (outgoing A x).Nodup := by
  rw [outgoing, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map ?_, (nodup_wires hA x).map ?_, ?_⟩
  · intro i j h
    have eq : i.val + 1 = j.val + 1 := congrArg (fun v : Vertex n => v.2.val) h
    exact Fin.ext (by omega)
  · exact fun a b h => congrArg Prod.fst h
  · intro v hv w hw he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
    have eq : i.val + 1 = 0 := congrArg (fun v : Vertex n => v.2.val) he
    omega

private def labels : List Label := List.finRange 4

private def cores (n : ℕ) : List (Core n) :=
  (List.finRange n).flatMap fun u =>
    labels.map (base u) ++ (List.finRange n).flatMap fun v =>
      labels.map (diff u v) ++ labels.flatMap (fun a => labels.map (tuple u v a))

private lemma mem_cores {n : ℕ} (x : Core n) : x ∈ cores n := by
  rcases x with ⟨u, a⟩ | ⟨⟨u, v⟩, d | ⟨a, b⟩⟩
  · exact List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_append_left _
      (List.mem_map_of_mem (List.mem_finRange _))⟩
  · exact List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_append_left _
        (List.mem_map_of_mem (List.mem_finRange _))⟩)⟩
  · exact List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨a, List.mem_finRange _,
          List.mem_map_of_mem (List.mem_finRange _)⟩)⟩)⟩

private lemma nodup_cores (n : ℕ) : (cores n).Nodup := by
  have hl : labels.Nodup := List.nodup_finRange _
  have hr : (List.finRange n).Nodup := List.nodup_finRange _
  unfold cores
  apply List.nodup_flatMap.mpr
  constructor
  · intro u _
    apply List.nodup_append.mpr
    refine ⟨hl.map (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2), ?_, ?_⟩
    · apply List.nodup_flatMap.mpr
      constructor
      · intro v _
        apply List.nodup_append.mpr
        refine ⟨hl.map (fun a b h => Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).2), ?_, ?_⟩
        · apply List.nodup_flatMap.mpr
          constructor
          · intro a _
            exact hl.map fun b c h =>
              (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2)).2
          · apply List.Pairwise.imp_of_mem _ hl
            intro a b _ _ hne z ha hb
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨j, _, he⟩ := List.mem_map.mp hb
            exact hne (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj he)).2)).1.symm
        · simp only [List.mem_map, List.mem_flatMap]
          rintro x ⟨a, _, rfl⟩ y ⟨b, _, c, _, rfl⟩
          simp [diff, tuple]
      · apply List.Pairwise.imp_of_mem _ hr
        intro v w _ _ hne x hx hy
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
        rcases hx with ⟨d, _, rfl⟩ | ⟨a, _, b, _, rfl⟩ <;>
          rcases hy with ⟨e, _, he⟩ | ⟨c, _, f, _, he⟩ <;>
          exact hne (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj he)).1).2.symm
    · simp only [List.mem_map, List.mem_flatMap, List.mem_append]
      rintro x ⟨a, _, rfl⟩ y ⟨v, _, hy⟩ he
      rcases hy with ⟨d, _, rfl⟩ | ⟨b, _, c, _, rfl⟩ <;> simp [base, diff, tuple] at he
  · let owner : Core n → Fin n := fun
      | .inl (u, _) => u
      | .inr ((u, _), _) => u
    apply List.Pairwise.imp_of_mem _ hr
    intro u v _ _ hne x hx hy
    have ident (w : Fin n) (z : Core n)
        (hz : z ∈ labels.map (base w) ++ (List.finRange n).flatMap fun j =>
          labels.map (diff w j) ++ labels.flatMap (fun a => labels.map (tuple w j a))) :
        owner z = w := by
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hz
      rcases hz with ⟨a, _, rfl⟩ | ⟨j, _, ⟨d, _, rfl⟩ | ⟨a, _, b, _, rfl⟩⟩ <;> rfl
    exact hne ((ident u x hx).symm.trans (ident v x hy))

private def edgeSet (n : ℕ) (A : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (cores n).flatMap fun x =>
    (outgoing A x).map fun y => ((vertexCode n (root x)).val, (vertexCode n y).val)

private lemma vertexCode_injective (n : ℕ) :
    Function.Injective (fun x => (vertexCode n x).val) :=
  Fin.val_injective.comp (vertexCode n).injective

private lemma edgeSet_mem {n : ℕ} {A : ℕ → ℕ → Bool} {x y : Vertex n} :
    ((vertexCode n x).val, (vertexCode n y).val) ∈ edgeSet n A ↔
      arc (fun u v => A u.val v.val = true) x y := by
  simp only [edgeSet, List.mem_flatMap, List.mem_map, mem_cores, true_and, Prod.mk.injEq,
    (vertexCode_injective n).eq_iff, mem_outgoing]
  constructor
  · rintro ⟨z, w, h, rfl, rfl⟩
    exact h
  · intro h
    have hx : x = root x.1 := Prod.ext rfl h.1
    exact ⟨x.1, y, hx ▸ h, hx.symm, rfl⟩

private lemma target_wf {n : ℕ} {A : ℕ → ℕ → Bool} (hA : ∀ u v, A u v = true → u < v) :
    WellFormed (vertexCount n, edgeSet n A) := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro x _
      exact (nodup_outgoing hA x).map fun y z h =>
        vertexCode_injective n (congrArg Prod.snd h)
    · apply List.Pairwise.imp_of_mem _ (nodup_cores n)
      intro x y _ _ hne e hx hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, he⟩ := List.mem_map.mp hy
      exact hne (congrArg Prod.fst (vertexCode_injective n (congrArg Prod.fst he)).symm)
  · intro e he
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp he
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    have ha := edgeSet_mem.mp he
    refine ⟨(vertexCode n _).isLt, (vertexCode n _).isLt, ?_, ?_⟩
    · intro hc
      have e := vertexCode_injective n hc
      exact arc_asymm ha (e ▸ ha)
    · exact fun hm => arc_asymm ha (edgeSet_mem.mp hm)

private def graphIso (n : ℕ) (A : ℕ → ℕ → Bool) :
    decorated (fun u v : Fin n => A u.val v.val = true) ≃g
      Graph (vertexCount n, edgeSet n A) where
  toEquiv := vertexCode n
  map_rel_iff' {x y} := by
    change _ ≠ _ ∧ (_ ∨ _) ↔ _
    simp only [(vertexCode n).injective.ne_iff, edgeSet_mem]
    rfl

/-! ### Emitting the graph in polynomial time -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Computability (encodeNat)

private lemma polyId : IsPolyTime (fun w : Bits => w) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Each step consumes one counter bit. The padding reserves room for its framed output.
private def sweepState (p : Polynomial ℕ) (x count out : Bits) : Bits :=
  let header := delimit x ++ count
  delimit header ++ (delimit out ++ List.replicate (2 * header.length * p.eval header.length) false)

private def sweepNext (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let h := firstFrame s
  let x := firstFrame h
  let count := (afterFrame h).tail
  sweepState p x count (f x count.length ++ firstFrame (afterFrame s))

private def sweep (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let t := sweepNext p f s
  if (afterFrame (firstFrame s)).isEmpty then s else
    if t.length ≤ s.length then t else s

private lemma sweep_step (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hf : ∀ x w, (f x w.length).length ≤ p.eval (delimit x ++ w).length)
    (x w out : Bits) (b : Bool) :
    sweep p f (sweepState p x (b :: w) out) =
      sweepState p x w (f x w.length ++ out) := by
  have hnext : sweepNext p f (sweepState p x (b :: w) out) =
      sweepState p x w (f x w.length ++ out) := by
    simp [sweepNext, sweepState]
  have hempty : (afterFrame (firstFrame (sweepState p x (b :: w) out))).isEmpty = false := by
    simp [sweepState]
  rw [sweep, hempty, hnext]
  simp only [Bool.false_eq_true, ite_false]
  apply ite_eq_left
  let m := (delimit x ++ w).length
  have hs : (delimit x ++ b :: w).length = m + 1 := by simp [m, Nat.add_assoc]
  have hpad : 2 * m * p.eval m + 2 * (f x w.length).length ≤
      2 * (m + 1) * p.eval (m + 1) := by
    calc
      _ ≤ 2 * m * p.eval m + 2 * p.eval m := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hf x w)) _
      _ = 2 * (m + 1) * p.eval m := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (TM2Composition.eval_mono p (Nat.le_succ m))
  have hm : 2 * x.length + 1 + w.length = m := by simp [m]
  simp only [sweepState, List.length_append, length_delimit, List.length_replicate, hs, hm]
  change 2 * m + 1 + (2 * ((f x w.length).length + out.length) + 1 +
      2 * m * p.eval m) ≤
    2 * (m + 1) + 1 + (2 * out.length + 1 + 2 * (m + 1) * p.eval (m + 1))
  omega

private lemma sweep_run (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hf : ∀ x w, (f x w.length).length ≤ p.eval (delimit x ++ w).length)
    (x w out : Bits) (k : ℕ) (hk : w.length ≤ k) :
    (sweep p f)^[k] (sweepState p x w out) =
      sweepState p x [] ((List.range w.length).flatMap (f x) ++ out) := by
  induction w generalizing k out with
  | nil =>
    have h : sweep p f (sweepState p x [] out) = sweepState p x [] out := by
      have z : afterFrame (firstFrame (sweepState p x [] out)) = [] := by
        rw [sweepState, firstFrame_delimit, afterFrame_delimit]
      simp [sweep, z]
    simpa using Function.iterate_fixed h k
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, sweep_step p f hf, ih _ _ (by simpa using hk)]
      simp [List.range_succ]

private lemma polySweep {f : Bits → ℕ → Bits}
    (hf : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime (fun s => f (a s) (b s).length))
    {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (fun x => (List.range (g x).length).flatMap (f x)) := by
  obtain ⟨p, hp⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  have hb x w : (f x w.length).length ≤ p.eval (delimit x ++ w).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit x ++ w)
  have hs {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
      IsPolyTime (fun x => sweepState p (a x) (b x) (c x)) := by
    have hh := polyPack ha hb
    have hr := hh.comp (polySize (Polynomial.C 2 * Polynomial.X * p))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hr
    exact polyPack hh (polyPack hc hr)
  have ha := polyFirstFrame.comp polyFirstFrame
  have hc := (polyFirstFrame.comp polyAfterFrame).comp polyTail
  have hn : IsPolyTime (sweepNext p f) :=
    hs ha hc (polyAppend (hf ha hc) (polyAfterFrame.comp polyFirstFrame))
  have he := (polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty
  have ht : IsPolyTime (sweep p f) := by
    unfold sweep
    simpa only [Function.comp_def, decide_eq_true_eq] using
      polyIte he polyId (polyIte ((polyPair polyId hn).comp polyLengthLe) hn polyId)
  have hrun := ht.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [sweep]
    split_ifs <;> omega)
  have hinit := hs polyId hg (polyConst [])
  convert ((hinit.comp hrun).comp polyAfterFrame).comp polyFirstFrame using 2 with x
  simp only [Function.comp_apply]
  have hl : (g x).length ≤ (bitEncode (sweepState p x (g x) [])).length + 1 := by
    simp only [sweepState, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  rw [sweep_run p f hb _ _ _ _ hl]
  simp [sweepState]

private def Unary (f : Bits → ℕ) : Prop :=
  IsPolyTime (fun x => List.replicate (f x) false)

private lemma Unary.length {f : Bits → Bits} (hf : IsPolyTime f) : Unary fun x => (f x).length := by
  simpa only [Unary, Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private lemma Unary.const (c : ℕ) : Unary fun _ => c := polyConst _

private lemma Unary.comp {f : Bits → Bits} {g : Bits → ℕ} (hg : Unary g) (hf : IsPolyTime f) :
    Unary (g ∘ f) := hf.comp hg

private lemma Unary.add {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x + b x := by
  simp only [Unary, List.replicate_add]
  exact polyAppend ha hb

private lemma Unary.mul {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x * b x := by
  have h := polySweep (f := fun x _ => List.replicate (b x) false)
    (fun h _ => h.comp hb) ha
  have rep (k l : ℕ) :
      (List.range k).flatMap (fun _ => List.replicate l false) = List.replicate (k * l) false := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.replicate_add,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simpa only [Unary, List.length_replicate, rep] using h

private lemma Unary.loop {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → Bits}
    (hf : ∀ {a : Bits → Bits} {b : Bits → ℕ}, IsPolyTime a → Unary b →
      IsPolyTime (fun s => f (a s) (b s))) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (f x)) := by
  simpa only [List.length_replicate] using
    polySweep (f := f) (fun ha hb => hf ha (.length hb)) hn

open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction in
private lemma Unary.encode {a : Bits → ℕ} (ha : Unary a) :
    IsPolyTime (fun x => encodeNat (a x)) := by
  let step : Unit → Bool → Unit × Bits := fun _ _ => ((), [true])
  have eq (w : Bits) : scan step (fun _ => []) () w = w.map (fun _ => true) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, step, ih]
  have ht : IsPolyTime (fun w : Bits => w.map (fun _ => true)) :=
    (funext eq) ▸ polyScan step (fun _ => []) ()
  have hc : IsPolyTime (fun x => encodeKG (a x) 0 []) := by
    have h : IsPolyTime (fun x => (List.replicate (a x) false).map (fun _ => true)) :=
      MetaMathlibExt.ComplexityTheory.IsPolyTime.comp ha ht
    simpa [encodeKG] using polyAppend h (polyConst [false, false])
  convert (((hc.comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame using 2 with x
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    cliqueToDensest, decodeKG_encodeKG]
  dsimp only
  rw [ite_eq_left (show ([] : Bits).length = (pairs 0).length by decide)]
  change encodeNat (a x) = firstFrame (afterFrame (afterFrame
    (delimit (encodeNat 0) ++ (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (encodeNat (a x)) ++ encodeNat ((a x).choose 2))))))
  simp

private lemma polyLevels {n : Bits → ℕ} (hn : Unary n) : Unary (fun x => levels (n x)) :=
  (hn.add ((Unary.const 2).mul (hn.mul hn))).add (.const 2)

private lemma polyVertexCount {n : Bits → ℕ} (hn : Unary n) :
    Unary (fun x => vertexCount (n x)) :=
  ((hn.mul (.const 4)).add ((hn.mul hn).mul (.const 20))).mul (polyLevels hn)

private lemma polyBaseId {u a : Bits → ℕ} (hu : Unary u) (ha : Unary a) :
    Unary (fun x => baseId (u x) (a x)) := (hu.mul (.const 4)).add ha

private lemma polyPairIndex {n u v : Bits → ℕ} (hn : Unary n) (hu : Unary u) (hv : Unary v) :
    Unary (fun x => u x * n x + v x) := (hu.mul hn).add hv

private lemma polyDiffId {n u v d : Bits → ℕ} (hn : Unary n) (hu : Unary u) (hv : Unary v)
    (hd : Unary d) : Unary (fun x => diffId (n x) (u x) (v x) (d x)) :=
  ((hn.mul (.const 4)).add ((polyPairIndex hn hu hv).mul (.const 20))).add hd

private lemma polyTupleId {n u v a b : Bits → ℕ} (hn : Unary n) (hu : Unary u) (hv : Unary v)
    (ha : Unary a) (hb : Unary b) : Unary (fun x => tupleId (n x) (u x) (v x) (a x) (b x)) :=
  polyDiffId hn hu hv ((Unary.const 4).add (polyBaseId ha hb))

private def pairWord (u v : ℕ) : Bits :=
  delimit (List.replicate u false) ++ List.replicate v false

-- The count and the second endpoint both close a frame. Only the first endpoint
-- is itself framed inside the edge payload.
private def frameStep (nested bit : Bool) : Bool × Bits :=
  let token := if bit then [true, false] else [false]
  if nested then (bit, token.flatMap (fun b => [true, b])) else (!bit, token)

private def framedGraph := scan frameStep (fun _ => []) false

private lemma framedGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    framedGraph (encodeE n es) = delimit (List.replicate n false) ++
      es.flatMap (fun e => delimit (pairWord e.1 e.2)) := by
  let read := scan frameStep (fun _ => [])
  have close k ys :
      read false (List.replicate k true ++ false :: ys) =
        delimit (List.replicate k false) ++ read true ys := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: read false (List.replicate k true ++ false :: ys) =
        true :: false :: (delimit (List.replicate k false) ++ read true ys)
      rw [ih]
  have edge u v ys :
      read true (List.replicate u true ++ false :: (List.replicate v true ++ false :: ys)) =
        delimit (pairWord u v) ++ read true ys := by
    induction u with
    | zero =>
      change true :: false :: read false (List.replicate v true ++ false :: ys) =
        true :: false :: (delimit (List.replicate v false) ++ read true ys)
      rw [close]
    | succ u ih =>
      change true :: true :: true :: false :: read true
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: ys)) =
        true :: true :: true :: false :: (delimit (pairWord u v) ++ read true ys)
      rw [ih]
  change read false _ = _
  rw [encodeE, close]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      edge, ih]

private def sourceSize (x : Bits) := (firstFrame (framedGraph x)).length

private def matchPair (x y : Bits) : Bool :=
  decide ((firstFrame x).length = (firstFrame y).length) &&
    decide ((afterFrame x).length = (afterFrame y).length)

private def adjacent (x : Bits) (u v : ℕ) : Bool :=
  decide (u < v) &&
    (anyF matchPair (pairWord u v) (afterFrame (framedGraph x)) ||
      anyF matchPair (pairWord v u) (afterFrame (framedGraph x)))

private lemma adjacent_lt (x : Bits) (u v : ℕ) (h : adjacent x u v = true) : u < v :=
  (show u < v ∧ _ by simpa only [adjacent, Bool.and_eq_true, decide_eq_true_eq] using h).1

private lemma adjacent_encode (n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    adjacent (encodeE n es) u v = true ↔ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  have hit (i j : ℕ) :
      anyF matchPair (pairWord i j) (afterFrame (framedGraph (encodeE n es))) = true ↔
        (i, j) ∈ es := by
    rw [framedGraph_encode, afterFrame_delimit]
    have he : es.flatMap (fun e => delimit (pairWord e.1 e.2)) =
        ((es.map fun e => pairWord e.1 e.2).map delimit).flatten := by
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    simp only [he, anyF, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa [matchPair, pairWord] using h
      exact hab
    · intro h
      exact ⟨_, ⟨(i, j), h, rfl⟩, by simp [matchPair]⟩
  simp [adjacent, hit]

private lemma polyFramedGraph : IsPolyTime framedGraph := polyScan _ _ _

private lemma unarySize : Unary sourceSize :=
  .length (polyFramedGraph.comp polyFirstFrame)

private lemma polyLenEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => decide ((a x).length = (b x).length)) := by
  simpa only [Function.comp_def, ← Bool.decide_and, ← le_antisymm_iff, List.length_replicate] using
    MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
      ((polyPair ha hb).comp polyLengthLe)

private lemma polyMatchPair :
    IsPolyTime (fun x => matchPair (firstFrame x) (afterFrame x)) :=
  MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    (polyLenEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyLenEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private lemma polyAdjacent {g : Bits → Bits} {u v : Bits → ℕ}
    (hg : IsPolyTime g) (hu : Unary u) (hv : Unary v) :
    IsPolyTime (fun x => adjacent (g x) (u x) (v x)) := by
  have lt : IsPolyTime (fun x => decide (u x < v x)) := by
    simpa [Function.comp_def, ← decide_not, Nat.not_le] using
      polyNotB ((polyPair hu hv).comp polyLengthLe)
  have hb := (hg.comp polyFramedGraph).comp polyAfterFrame
  exact MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and lt
    (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or
      (polyAnyF polyMatchPair (polyPack hu hv) hb)
      (polyAnyF polyMatchPair (polyPack hv hu) hb))

private def leafEdges (n t i : ℕ) : List (ℕ × ℕ) :=
  (List.range (t + 2)).map fun k => (i * levels n, i * levels n + (k + 1))

private def baseEdges (n u : ℕ) (a : Label) :=
  leafEdges n u (baseId u a.val)

private def diffEdges (n u v : ℕ) (d : Label) :=
  leafEdges n (n + 2 * (u * n + v)) (diffId n u v d.val)

private def tupleWires (n u v : ℕ) (a b : Label) (on : Bool) : List (ℕ × ℕ) :=
  let src := tupleId n u v a.val b.val * levels n
  if on then
    [(src, baseId u a.val * levels n), (src, baseId v b.val * levels n),
      (src, diffId n u v (b - a).val * levels n)]
  else []

private def tupleEdges (n u v : ℕ) (a b : Label) (on : Bool) :=
  leafEdges n (n + 2 * (u * n + v) + 1) (tupleId n u v a.val b.val) ++ tupleWires n u v a b on

private def pairEdges (n u v : ℕ) (on : Bool) :=
  (labels.flatMap (diffEdges n u v)) ++
    (labels.flatMap fun a => labels.flatMap fun b => tupleEdges n u v a b on)

private def rawEdges (n : ℕ) (A : ℕ → ℕ → Bool) :=
  (List.range n).flatMap fun u => (labels.flatMap (baseEdges n u)) ++
    (List.range n).flatMap fun v => pairEdges n u v (A u v)

private lemma leafs_code {n : ℕ} (x : Core n) :
    (List.finRange (tag x + 2)).map (fun k =>
      ((vertexCode n (root x)).val, (vertexCode n (leaf x k)).val)) =
    leafEdges n (tag x) (coreCode n x).val := by
  rw [leafEdges, ← List.map_coe_finRange_eq_range, List.map_map]
  simp [Function.comp_def, code_vertex, leaf, root]

private lemma raw_eq (n : ℕ) (A : ℕ → ℕ → Bool) : rawEdges n A = edgeSet n A := by
  have hb (u : Fin n) (a : Label) :
      (outgoing A (base u a)).map
        (fun y => ((vertexCode n (root (base u a))).val, (vertexCode n y).val)) =
      baseEdges n u.val a := by
    simp only [outgoing, List.map_map, Function.comp_def, leafs_code,
      baseEdges, code_base, show wires A (base u a) = [] from rfl, List.map_nil,
      List.append_nil]
    rfl
  have hd (u v : Fin n) (d : Label) :
      (outgoing A (diff u v d)).map
        (fun y => ((vertexCode n (root (diff u v d))).val, (vertexCode n y).val)) =
      diffEdges n u.val v.val d := by
    simp only [outgoing, List.map_map, Function.comp_def, leafs_code,
      diffEdges, code_diff, show wires A (diff u v d) = [] from rfl, List.map_nil,
      List.append_nil]
    rfl
  have ht (u v : Fin n) (a b : Label) :
      (outgoing A (tuple u v a b)).map
        (fun y => ((vertexCode n (root (tuple u v a b))).val, (vertexCode n y).val)) =
      tupleEdges n u.val v.val a b (A u.val v.val) := by
    have hwire : wires A (tuple u v a b) =
        if A u.val v.val then [base u a, base v b, diff u v (b - a)] else [] := rfl
    have htag : tag (tuple u v a b) = n + 2 * (u.val * n + v.val) + 1 := rfl
    simp only [outgoing, List.map_append, List.map_map, Function.comp_def, leafs_code,
      tupleEdges, htag, code_tuple]
    by_cases h : A u.val v.val = true <;>
      simp [tupleWires, hwire, h, code_vertex, root, code_base, code_diff, code_tuple]
  simp only [edgeSet, cores, rawEdges, pairEdges, ← List.map_coe_finRange_eq_range (n := n),
    List.flatMap_assoc, List.flatMap_append, List.flatMap_map, hb, hd, ht]

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private lemma encode_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private lemma encode_flatMap {α β : Type} [BitstringEncoding β] (l : List α) (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap (fun a => bitEncode (f a)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private lemma polyConcat {α : Type} (l : List α) (f : α → Bits → Bits)
    (hf : ∀ a ∈ l, IsPolyTime (f a)) :
    IsPolyTime (fun x => l.flatMap (fun a => f a x)) := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
    exact polyAppend (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private lemma polyEncodeEdge {u v : Bits → ℕ} (hu : Unary u) (hv : Unary v) :
    IsPolyTime (fun x => delimit (bitEncode (u x, v x))) :=
  (polyPack hu.encode hv.encode).comp polyDelimit

private lemma polyLeafEdges {n t i : Bits → ℕ} (hn : Unary n) (ht : Unary t) (hi : Unary i) :
    IsPolyTime (fun x => bitEncode (leafEdges (n x) (t x) (i x))) := by
  simp only [leafEdges, bitEncode_eq_flatMap, List.flatMap_map]
  apply (ht.add (.const 2)).loop
  intro f k hf hk
  have hr := (hi.mul (polyLevels hn)).comp hf
  exact polyEncodeEdge hr (hr.add (hk.add (.const 1)))

private lemma polyTupleWires {n u v : Bits → ℕ} {on : Bits → Bool}
    (hn : Unary n) (hu : Unary u) (hv : Unary v) (a b : Label) (hA : IsPolyTime on) :
    IsPolyTime (fun x => bitEncode (tupleWires (n x) (u x) (v x) a b (on x))) := by
  have hl := polyLevels hn
  have hq := (polyTupleId hn hu hv (.const a.val) (.const b.val)).mul hl
  have h₁ := polyEncodeEdge hq ((polyBaseId hu (.const a.val)).mul hl)
  have h₂ := polyEncodeEdge hq ((polyBaseId hv (.const b.val)).mul hl)
  have h₃ := polyEncodeEdge hq ((polyDiffId hn hu hv (.const (b - a).val)).mul hl)
  convert polyIte hA (polyAppend h₁ (polyAppend h₂ h₃)) (polyConst []) using 2 with x
  unfold tupleWires
  cases on x <;> simp [bitEncode_eq_flatMap]

private lemma polyPairEdges {n u v : Bits → ℕ} {on : Bits → Bool}
    (hn : Unary n) (hu : Unary u) (hv : Unary v) (hA : IsPolyTime on) :
    IsPolyTime (fun x => bitEncode (pairEdges (n x) (u x) (v x) (on x))) := by
  unfold pairEdges
  simp only [encode_append, encode_flatMap]
  have ht := hn.add ((Unary.const 2).mul (polyPairIndex hn hu hv))
  apply polyAppend
  · apply polyConcat
    intro d _
    exact polyLeafEdges hn ht (polyDiffId hn hu hv (.const d.val))
  · apply polyConcat
    intro a _
    apply polyConcat
    intro b _
    simp only [tupleEdges, encode_append]
    exact polyAppend
      (polyLeafEdges hn (ht.add (.const 1)) (polyTupleId hn hu hv (.const a.val) (.const b.val)))
      (polyTupleWires hn hu hv a b hA)

private def convertGraph (x : Bits) : Bits :=
  bitEncode (vertexCount (sourceSize x), rawEdges (sourceSize x) (adjacent x))

private lemma polyConvert : IsPolyTime convertGraph := by
  apply polyPack (polyVertexCount unarySize).encode
  simp only [rawEdges, encode_flatMap, encode_append]
  apply unarySize.loop
  intro g u hg hu
  apply polyAppend
  · apply polyConcat
    intro a _
    exact polyLeafEdges (unarySize.comp hg) hu (polyBaseId hu (.const a.val))
  · apply (unarySize.comp hg).loop
    intro f v hf hv
    exact polyPairEdges ((unarySize.comp hg).comp hf) (hu.comp hf) hv
      (polyAdjacent (hf.comp hg) (hu.comp hf) hv)

/-! ### Correctness on the source encoding -/

private lemma target_correct (n : ℕ) (es : List (ℕ × ℕ)) :
    FixedPointFreeAutomorphismFeasible (vertexCount n, edgeSet n (adjacent (encodeE n es))) ↔
      (edgeGraph n es).Colorable 3 := by
  let A := adjacent (encodeE n es)
  let H (u v : Fin n) := A u.val v.val = true
  let e := graphIso n A
  have adj_of_h {u v : Fin n} (h : H u v) : (edgeGraph n es).Adj u v := by
    have h' := (adjacent_encode n es u.val v.val).mp h
    exact ⟨fun eq => h'.1.ne (congrArg Fin.val eq), h'.2⟩
  have h_of_adj {u v : Fin n} (h : (edgeGraph n es).Adj u v) (hlt : u.val < v.val) : H u v :=
    (adjacent_encode n es u.val v.val).mpr ⟨hlt, h.2⟩
  constructor
  · rintro ⟨f, hf⟩
    let g : decorated H ≃g decorated H := (e.trans f).trans e.symm
    have hmove x : g x ≠ x := by
      intro eq
      apply hf (e x)
      change e.symm (f (e x)) = x at eq
      simpa using congrArg e eq
    obtain ⟨c, hc, hp⟩ := backward
      (fun u v h => (adj_of_h h).ne) g hmove
    refine ⟨SimpleGraph.Coloring.mk (fun u => asColor (c u)) (fun {u v} h => ?_)⟩
    intro eq
    have he := asColor_inj (hc u) (hc v) eq
    have hn : u.val ≠ v.val := fun hv => h.ne (Fin.ext hv)
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact hp u v (h_of_adj h hh) he
    · exact hp v u (h_of_adj h.symm hh) he.symm
  · rintro ⟨c⟩
    obtain ⟨g, hg⟩ := forward (fun u => asLabel_ne (c u))
      (fun _ _ h => asLabel_injective.ne (c.valid (adj_of_h h)))
    refine ⟨(e.symm.trans g).trans e, fun x eq => hg (e.symm x) ?_⟩
    exact e.injective (show e (g (e.symm x)) = e (e.symm x) by simpa using eq)

private lemma convert_correct (n : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    col3Dec (encodeE n es) = fixedPointFreeAutomorphismDec (convertGraph (encodeE n es)) := by
  have hn : sourceSize (encodeE n es) = n := by
    simp [sourceSize, framedGraph_encode]
  have hw := target_wf (n := n) (adjacent_lt (encodeE n es))
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right h, convertGraph, hn, raw_eq]
  simp only [fixedPointFreeAutomorphismDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  exact (target_correct n es).symm

/-- **SAT reduces to FIXED-POINT-FREE AUTOMORPHISM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lubiw (1981). -/
public theorem satDec_polyManyOneRed_fixedPointFreeAutomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fixedPointFreeAutomorphismDec
    := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    exact convert_correct _ _ (by simpa using colSt_em_lt φ)
  · apply convert_correct 4
    decide

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism
