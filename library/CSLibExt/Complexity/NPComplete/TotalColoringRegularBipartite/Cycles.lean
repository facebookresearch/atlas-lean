/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Coloring
public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Scans
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Enum

/-!
# Cycling through the occurrences of a vertex

Filter the list of occurrences by label, keeping their order. A wire goes from position
`i` to position `i + 1` modulo the length of this filtered list. Singleton lists give
fixed points, including all the auxiliary positions private to one test.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network

open Cslib.Complexity.PolynomialEncoding Function

/-- A raw occurrence (edge, position) or a raw vertex (edge, slot number). -/
public abbrev Tag := (ℕ × ℕ) × ℕ

private noncomputable def fiber (n : ℕ) (es : List (ℕ × ℕ)) (x : Tag) :=
  (es.product (List.range (n + 3))).filter (fun z => flag (key z = key x))

private def consecutive (l : List Tag) (x y : Tag) : Prop :=
  ∃ a ∈ l.zipIdx, a.1 = x ∧ ∃ b ∈ l.zipIdx, b.1 = y ∧ b.2 = (a.2 + 1) % l.length

/-- The cyclic successor relation on the occurrences with the same label as `x`. -/
public def Next (n : ℕ) (es : List (ℕ × ℕ)) (x y : Tag) : Prop :=
  consecutive (fiber n es x) x y

private theorem consecutive_iff {l : List Tag} (hl : l.Nodup) {x y : Tag} (hx : x ∈ l) :
    consecutive l x y ↔ l.formPerm x = y := by
  simp only [consecutive, List.exists_mem_zipIdx']
  constructor
  · rintro ⟨i, hi, rfl, j, hj, rfl, rfl⟩
    exact List.formPerm_apply_getElem l hl i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    intro h
    exact ⟨i, hi, rfl, _, Nat.mod_lt (i + 1) (Nat.zero_le i |>.trans_lt hi),
      (List.formPerm_apply_getElem l hl i hi).symm.trans h, rfl⟩

private theorem raw_key : PolyRaw key := by
  have x : PolyRaw (fun z : Tag => z.1) := PolyRaw.fst
  have t : PolyRaw (fun z : Tag => z.2) := PolyRaw.snd
  have z : PolyRaw (fun _ : Tag => 0) := PolyRaw.const (0 : ℕ)
  exact (PolyRaw.ite ((t.pair z).comp PolyRaw.natEq)
    (z.pair ((x.comp PolyRaw.fst).pair z)) (PolyRaw.ite
      ((t.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
      (z.pair ((x.comp PolyRaw.snd).pair z)) (t.pair x))).congr fun a => by simp [key]

variable {A : Type} [BitstringEncoding A]

private theorem tag_eq {x y : A → Tag} (hx : PolyRaw x) (hy : PolyRaw y) :
    Scan (fun a => x a = y a) := by
  apply ((Scan.edgeEq (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst)).and
    (Scan.eq (hx.comp PolyRaw.snd) (hy.comp PolyRaw.snd))).iff
  exact fun _ => Prod.ext_iff.symm

/-- For fixed `n`, if the edge list and two tags are raw polynomial-time maps (`PolyRaw`)
on the same encoded input type, the test that the second tag immediately follows the first
at its label is also raw polynomial-time. -/
public theorem scan_next (n : ℕ) {es : A → List (ℕ × ℕ)} {x y : A → Tag}
    (he : PolyRaw es) (hx : PolyRaw x) (hy : PolyRaw y) :
    Scan (fun a => Next n (es a) (x a) (y a)) := by
  have hf : PolyRaw (fun a => fiber n (es a) (x a)) := by
    apply Scan.filter (r := fun a b => key b = key (x a))
      (Scan.product he (PolyRaw.const (List.range (n + 3))))
    have u : PolyRaw (fun p : A × Tag => key p.2) := PolyRaw.snd.comp raw_key
    have v : PolyRaw (fun p : A × Tag => key (x p.1)) := PolyRaw.fst.comp (hx.comp raw_key)
    apply ((Scan.eq (u.comp PolyRaw.fst) (v.comp PolyRaw.fst)).and
      (Scan.edgeEq (u.comp PolyRaw.snd) (v.comp PolyRaw.snd))).iff
    exact fun _ => Prod.ext_iff.symm
  have hz := hf.comp PolyRaw.zipIdx
  unfold Next consecutive
  apply Scan.ex hz
  refine (tag_eq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp hx)).and ?_
  apply Scan.ex (PolyRaw.fst.comp hz)
  have u : PolyRaw (fun p : (A × Tag × ℕ) × Tag × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have v : PolyRaw (fun p : (A × Tag × ℕ) × Tag × ℕ => p.1.2.2) := PolyRaw.fst.comp
    (PolyRaw.snd.comp PolyRaw.snd)
  have hm : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  exact (tag_eq (PolyRaw.snd.comp PolyRaw.fst) (u.comp hy)).and
    (Scan.eq (PolyRaw.snd.comp PolyRaw.snd)
      (((v.comp PolyRaw.succ).pair (u.comp (hf.comp PolyRaw.length))).comp hm))

/-- For a list of distinct edges, the raw successor test gives a permutation of typed
occurrences. A total coloring of its network exists exactly when the edges admit a proper
coloring of their endpoints from the palette `Fin (n + 4)`. -/
public theorem cycles (n : ℕ) (es : List (ℕ × ℕ)) (hd : es.Nodup) :
    ∃ p : Equiv.Perm (Fin es.length × Ix n),
      (∀ x y, Next n es (es.get x.1, x.2.val) (es.get y.1, y.2.val) ↔ p x = y) ∧
      (Paint p ↔ ∃ c : ℕ → Hue n, ∀ e ∈ es, c e.1 ≠ c e.2) := by
  let code (o : Fin es.length × Ix n) : Tag := (es.get o.1, o.2.val)
  let l o := fiber n es (code o)
  have inj : Injective code := by
    intro a b h
    exact Prod.ext (hd.injective_get (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have nodup (o) : (l o).Nodup := (hd.product List.nodup_range).filter _
  have mem (o) : code o ∈ l o := List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨es.get_mem _, List.mem_range.mpr o.2.isLt⟩, flag_true.mpr rfl⟩
  have cover (o z) (hz : z ∈ l o) : ∃ x, code x = z := by
    obtain ⟨he, ht⟩ := List.mem_product.mp (List.mem_filter.mp hz).1
    obtain ⟨e, he⟩ := List.mem_iff_get.mp he
    exact ⟨(e, ⟨z.2, List.mem_range.mp ht⟩), Prod.ext he rfl⟩
  have same {x y} (h : key (code x) = key (code y)) : l x = l y := by
    simp only [l, fiber, h]
  choose σ hσ using fun o => cover o _ (List.formPerm_apply_mem_of_mem (mem o))
  have preserves (o) : key (code (σ o)) = key (code o) := by
    rw [hσ]
    exact flag_true.mp (List.mem_filter.mp (List.formPerm_apply_mem_of_mem (mem o))).2
  have hinj : Injective σ := by
    intro a b h
    have he := same ((preserves a).symm.trans ((congrArg (key ∘ code) h).trans (preserves b)))
    apply inj
    apply (l b).formPerm.injective
    rw [← hσ b, ← h, hσ, he]
  let p := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨p, ?_, ?_⟩
  · intro x y
    change consecutive (l x) (code x) (code y) ↔ σ x = y
    rw [consecutive_iff (nodup x) (mem x), ← hσ, inj.eq_iff]
  have constant (g : Fin es.length × Ix n → Hue n) : (∀ o, g (p o) = g o) ↔
      g.FactorsThrough (fun o => key (code o)) := by
    refine ⟨fun hg a b hab => ?_, fun h o => h (preserves o)⟩
    -- On the filtered list, invariance under successor implies equality to the first entry.
    let G := Function.extend code g (fun _ => 0)
    have hg' (x) : G (code x) = g x := inj.extend_apply _ _ _
    have next (z) (hz : z ∈ l a) : G ((l a).formPerm z) = G z := by
      obtain ⟨x, rfl⟩ := cover _ _ hz
      have he := same (flag_true.mp (List.mem_filter.mp hz).2)
      rw [← he, ← hσ x, hg', hg']
      exact hg x
    have pos := List.length_pos_of_mem (mem a)
    have all (i : ℕ) (hi : i < (l a).length) : G (l a)[i] = G (l a)[0] := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have h := next _ (List.getElem_mem (l := l a) (show i < (l a).length by omega))
        rw [List.formPerm_apply_lt_getElem _ (nodup a) i hi] at h
        exact h.trans (ih (by omega))
    have eq (x) (hx : code x ∈ l a) : g x = G (l a)[0] := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
      rw [← hg', ← he]
      exact all i hi
    exact (eq a (mem a)).trans (eq b (same hab ▸ mem b)).symm
  rw [signals_iff p es.get hd.injective_get constant]
  exact exists_congr fun c => ⟨fun h e he => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact h i, fun h i => h _ (es.get_mem i)⟩

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network
