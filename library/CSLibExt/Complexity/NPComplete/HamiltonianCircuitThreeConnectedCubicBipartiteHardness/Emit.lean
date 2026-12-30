/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Source
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsSatDecPolyManyOneRedHamiltonianCircuitChordalGraphs
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Computing the graph on bit strings

The chordal Hamiltonian circuit reduction's polynomial-time map reframes the
unary fields of a directed path instance. Enumerate ordered pairs of output labels
and test adjacency by arithmetic on the quotients and remainders and a lookup in
the input arc list. Both templates have constant size. The number of labels is
quadratic in the unary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

namespace Emit

open BinaryNatGcd (mod2)

private abbrev Edges := List (ℕ × ℕ)

section Tests

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

private def Test (p : α → Prop) : Prop :=
  ∃ b : α → Bool, PolyRaw b ∧ ∀ a, b a = true ↔ p a

private theorem Test.raw {p : α → Prop} [DecidablePred p] (h : Test p) :
    PolyRaw fun a => decide (p a) := by
  obtain ⟨b, hb, e⟩ := h
  exact hb.congr fun a => Bool.eq_iff_iff.mpr (by simp [e])

private theorem Test.and {p q : α → Prop} (h : Test p) (g : Test q) :
    Test fun a => p a ∧ q a := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨c, hc, d⟩ := g
  exact ⟨_, PolyRaw.and_comp hb hc, by simp [e, d]⟩

private theorem Test.or {p q : α → Prop} (h : Test p) (g : Test q) :
    Test fun a => p a ∨ q a := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨c, hc, d⟩ := g
  exact ⟨_, PolyRaw.or_comp hb hc, by simp [e, d]⟩

private theorem Test.not {p : α → Prop} (h : Test p) : Test fun a => ¬p a := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨_, PolyRaw.not_comp hb, fun a => by simp [← e]⟩

private theorem Test.ite {p : α → Prop} [DecidablePred p] (h : Test p) {f g : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => if p a then f a else g a :=
  PolyRaw.ite_comp h.raw hf hg

private theorem eqN {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    Test fun a => x a = y a :=
  ⟨_, BinaryNatGcd.eq2 hx hy, by simp⟩

private theorem leN {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    Test fun a => x a ≤ y a :=
  ⟨_, BinaryNatGcd.le2 hx hy, by simp⟩

private theorem ltN {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    Test fun a => x a < y a :=
  ⟨_, BinaryNatGcd.lt2 hx hy, by simp⟩

private theorem eqB {x y : α → Bool} (hx : PolyRaw x) (hy : PolyRaw y) :
    Test fun a => x a = y a :=
  ⟨_, PolyRaw.decide_eq hx hy, by simp⟩

private theorem fixed {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y)
    (bx : ∀ a, x a < 67) (by' : ∀ a, y a < 67) (r : ℕ → ℕ → Prop) :
    Test fun a => r (x a) (y a) := by
  classical
  let table := ((List.range 67) ×ˢ (List.range 67)).filter (fun z => decide (r z.1 z.2))
  exact ⟨_, PolyRaw.decide_mem (hx.pair hy) (PolyRaw.const table),
    fun a => by simp [table, bx, by']⟩

private theorem template {x y : α → ℕ} {b : α → Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (hb : PolyRaw b) : Test fun a => internal (b a) (x a % 66 + 1) (y a % 66 + 1) := by
  have get (t) := fixed ((mod2 hx (.const 66)).natAdd (.const 1))
    ((mod2 hy (.const 66)).natAdd (.const 1)) (by intro a; omega) (by intro a; omega)
    (internal t)
  obtain ⟨u, hu, h₁⟩ := get true
  obtain ⟨v, hv, h₂⟩ := get false
  refine ⟨_, hb.ite hu hv, ?_⟩
  intro a
  cases e : b a <;> simp [h₁, h₂, e]

private theorem pathArc {s t n i j : α → ℕ} {es : α → Edges}
    (hs : PolyRaw s) (ht : PolyRaw t) (hn : PolyRaw n) (he : PolyRaw es)
    (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => closed (s a) (t a) (n a) (es a) (i a) (j a) := by
  have edge : Test (fun a => (i a, j a) ∈ es a) :=
    ⟨_, PolyRaw.decide_mem (hi.pair hj) he, by simp⟩
  exact ((eqN hi hj).not.and (((eqN hi hn).and (eqN hj hs)).or
    (((eqN hi ht).and (eqN hj hn)).or ((ltN hi hn).and
      ((ltN hj hn).and ((eqN hj hs).or edge)))))).raw

private theorem siteRaw {k x : α → ℕ} (hk : PolyRaw k) (hx : PolyRaw x) :
    PolyRaw fun a => site (k a) (x a) := by
  have hw := ((PolyRaw.const 6).natMul hk).natAdd (.const 3)
  have hq := hx.natDiv (.const 66)
  have hp := mod2 hq hw
  have col := ((eqN hp (.const 0)).or ((eqN hp (.const 2)).or
    ((leN (.const 3) hp).and (eqN (mod2 hp (.const 2)) (.const 1))))).raw
  have nz : PolyRaw (fun a => x a % 66 != 0) := by
    exact ((eqN (mod2 hx (.const 66)) (.const 0)).not.raw).congr fun a =>
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, bne_iff_ne])
  exact (PolyRaw.boolOp (· != ·) col nz).pair ((hq.natDiv hw).pair hp)

private theorem forwardTest {k p q : α → ℕ} (hk : PolyRaw k) (hp : PolyRaw p) (hq : PolyRaw q) :
    Test fun a => forward (k a) (p a) (q a) := by
  have size := (PolyRaw.const 6).natMul hk
  have rem := mod2 hp (.const 6)
  have first := (eqN hp (.const 0)).and (eqN hq (.const 1))
  have fork := (eqN hp (.const 1)).and ((eqN hq (.const 3)).or (eqN hq (.const 5)))
  have cap := (eqN hp (.const 2)).and ((eqN (hq.natAdd (.const 2)) size).or
    (eqN hq (size.natAdd (.const 2))))
  have local₁ := (eqN rem (.const 2)).not.and (eqN hq (hp.natAdd (.const 1)))
  have local₂ := (eqN rem (.const 3)).and (eqN hq (hp.natAdd (.const 5)))
  have rail₁ := (eqN rem (.const 4)).and (eqN hq (hp.natAdd (.const 5)))
  have rail₂ := (eqN rem (.const 2)).and (eqN hq (hp.natAdd (.const 3)))
  exact first.or (fork.or (cap.or ((leN (.const 3) hp).and
    (local₁.or (local₂.or (rail₁.or rail₂))))))

private theorem scaffoldTest {k : α → ℕ} {u v : α → Site}
    (hk : PolyRaw k) (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => scaffold (k a) (u a) (v a) := by
  have same := eqB (hu.comp .fst) (hv.comp .fst)
  have i := hu.comp .snd_fst
  have j := hv.comp .snd_fst
  have p := hu.comp .snd_snd
  have q := hv.comp .snd_snd
  have localE := same.and ((eqN i j).and ((forwardTest hk p q).or (forwardTest hk q p)))
  have ij := eqN i j
  have bridge := ij.and ((eqN p (.const 0)).and (eqN q (.const 0)))
  have cap := ij.and (((eqN p (.const 0)).and (eqN q (.const 2))).or
    ((eqN p (.const 2)).and (eqN q (.const 0))))
  have cross (m : ℕ) := (eqN p (((PolyRaw.const 6).natMul j).natAdd (.const m))).and
    (eqN q (((PolyRaw.const 6).natMul i).natAdd (.const m)))
  simpa only [scaffold, active, allowed, ite_self, and_true, near, leaf] using
    (localE.or (same.not.and (bridge.or (cross 7)))).or (same.not.and (cap.or (cross 6)))

private theorem lockedRaw {arc : α → ℕ → ℕ → Bool} {u : α → Site}
    (h : ∀ {x y : α → ℕ}, PolyRaw x → PolyRaw y → PolyRaw fun a => arc a (x a) (y a))
    (hu : PolyRaw u) : PolyRaw fun a => locked (arc a) (u a) := by
  have i := hu.comp .snd_fst
  have p := hu.comp .snd_snd
  have j := (p.natSub (.const 7)).natDiv (.const 6)
  have ok := (hu.comp .fst).ite (h j i) (h i j)
  have r := mod2 p (.const 6)
  exact ((eqN p (.const 2)).or ((eqN r (.const 0)).or ((leN (.const 7) p).and
    ((eqN r (.const 1)).and (eqB ok (.const false)))))).raw

private theorem slotRaw {u v : α → Site} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun a => slot (u a) (v a) := by
  have p := hu.comp .snd_snd
  have q := hv.comp .snd_snd
  have z := PolyRaw.const (α := α) (0 : ℕ)
  have o := PolyRaw.const (α := α) (1 : ℕ)
  have t := PolyRaw.const (α := α) (2 : ℕ)
  have bridge := (eqN q o).ite z ((eqN q z).ite o t)
  have fork := (eqN q z).ite z ((eqN q (.const 3)).ite o t)
  have cap := (eqN q z).ite t ((eqN (mod2 q (.const 6)) (.const 4)).ite z o)
  have r := mod2 p (.const 6)
  have left := (eqN r (.const 3)).ite (eqN q (p.natAdd (.const 5))).raw (eqN (q.natAdd o) p).raw
  have right := (eqN r t).ite (eqN (q.natAdd (.const 5)) p).raw (eqN q (p.natAdd o)).raw
  have last := (eqB (hu.comp .fst) (hv.comp .fst)).not.ite t (left.ite z (right.ite o t))
  refine ((eqN p z).ite bridge ((eqN p o).ite fork ((eqN p t).ite cap last))).congr ?_
  intro a
  simp only [slot, Bool.ite_eq_true_distrib, decide_eq_true_eq]

private theorem terminalRaw {b : α → Bool} {i : α → ℕ} (hb : PolyRaw b) (hi : PolyRaw i) :
    PolyRaw fun a => terminal (b a) (i a) := by
  exact (eqN hi (.const 0)).ite (hb.ite (.const 33) (.const 2))
    ((eqN hi (.const 1)).ite (.const 66) (hb.ite (.const 9) (.const 34)))

private theorem joinedTest {k x y : α → ℕ} {arc : α → ℕ → ℕ → Bool}
    (h : ∀ {i j : α → ℕ}, PolyRaw i → PolyRaw j → PolyRaw fun a => arc a (i a) (j a))
    (hk : PolyRaw k) (hx : PolyRaw x) (hy : PolyRaw y) :
    Test fun a => joined (k a) (arc a) (x a) (y a) := by
  have hu := siteRaw hk hx
  have hv := siteRaw hk hy
  have i := mod2 hx (.const 66)
  have j := mod2 hy (.const 66)
  have eq : Test (fun a => site (k a) (x a) = site (k a) (y a)) := by
    have t := (eqB (hu.comp .fst) (hv.comp .fst)).and
      ((eqN (hu.comp .snd_fst) (hv.comp .snd_fst)).and
        (eqN (hu.comp .snd_snd) (hv.comp .snd_snd)))
    simpa only [Prod.ext_iff] using t
  have inside := template hx hy (lockedRaw h hu)
  have contact := terminalRaw (lockedRaw h hv) (slotRaw hv hu)
  have a := eqN i (.const 0)
  have b := (eqN j (.const 0)).not
  exact (a.not.and (b.and (eq.and inside))).or
    (a.and (b.and ((scaffoldTest hk hu hv).and (eqN (j.natAdd (.const 1)) contact))))

end Tests

private abbrev Unary := List (List Bool)
private abbrev Input := Unary × Unary × Unary × List (Unary × Unary)

private noncomputable def build (a : Input) :=
  render (a.2.2.1.length + 1) (closed a.1.length a.2.1.length a.2.2.1.length
    (a.2.2.2.map fun e => (e.1.length, e.2.length)))

private theorem buildRaw : PolyRaw build := by
  classical
  have hs : PolyRaw (fun a : Input => a.1.length) := PolyRaw.fst.comp .length
  have ht : PolyRaw (fun a : Input => a.2.1.length) := PolyRaw.snd_fst.comp .length
  have hn : PolyRaw (fun a : Input => a.2.2.1.length) := (PolyRaw.snd_snd.comp .fst).comp .length
  have hk := hn.natAdd (.const 1)
  have he : PolyRaw (fun a : Input => a.2.2.2.map fun e => (e.1.length, e.2.length)) :=
    PolyRaw.listMap (f := fun _ (e : Unary × Unary) => (e.1.length, e.2.length))
      (PolyRaw.snd_snd.comp .snd) ((PolyRaw.snd_fst.comp .length).pair
        (PolyRaw.snd_snd.comp .length))
  let n (a : Input) := (a.2.2.1.length + 1) * width (a.2.2.1.length + 1) * 66
  have size : PolyRaw n :=
    (hk.natMul (((PolyRaw.const 6).natMul hk).natAdd (.const 3))).natMul (.const 66)
  let X : Polynomial ℕ := Polynomial.X
  have range := size.range ((X + 1) * (6 * (X + 1) + 3) * 66) (by
    intro a
    have bound : a.2.2.1.length ≤ (bitEncode a).length := by
      obtain ⟨s, t, m, es⟩ := a
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      have := PolyRaw.length_le_encode_list m
      omega
    simp only [n, width, X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl)
  have pairs : PolyRaw (fun a => List.range (n a) ×ˢ List.range (n a)) :=
    PolyRaw.listFlatMap (f := fun a i => (List.range (n a)).map (Prod.mk i)) range
      (PolyRaw.listMap (f := fun a j => (a.2, j)) (PolyRaw.fst.comp range)
        ((PolyRaw.fst.comp .snd).pair .snd))
  let arcs := fun a : Input => closed a.1.length a.2.1.length a.2.2.1.length
    (a.2.2.2.map fun e => (e.1.length, e.2.length))
  have ha {i j : Input × (ℕ × ℕ) → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
      PolyRaw fun a => arcs a.1 (i a) (j a) :=
    pathArc (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp hn)
      (PolyRaw.fst.comp he) hi hj
  have choose (i j : Input × (ℕ × ℕ) → ℕ) (hi : PolyRaw i) (hj : PolyRaw j) :=
    joinedTest (arc := fun a => arcs a.1) (fun {_ _} => ha) (PolyRaw.fst.comp hk) hi hj
  refine size.pair (PolyRaw.filter_comp (p := fun a z => decide (z.1 < z.2 ∧
    (joined (a.2.2.1.length + 1) (arcs a) z.1 z.2 ∨
      joined (a.2.2.1.length + 1) (arcs a) z.2 z.1))) pairs ?_)
  exact ((ltN PolyRaw.snd_fst PolyRaw.snd_snd).and
    ((choose _ _ .snd_fst .snd_snd).or (choose _ _ .snd_snd .snd_fst))).raw

/-- A polynomial-time bit map produces the rendered graph on every encoded directed
path instance, including ones with duplicate arcs or out-of-range endpoints. -/
public theorem transducer : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ s t n es, f (Path.encodeP s t n es) = bitEncode (render (n + 1) (closed s t n es)) := by
  obtain ⟨f, hf, he⟩ := buildRaw
  refine ⟨f ∘ HamiltonianCircuitChordalGraphs.reframe 0,
    HamiltonianCircuitChordalGraphs.isPolyTime_reframe.comp hf, fun s t n es => ?_⟩
  rw [Function.comp_apply, HamiltonianCircuitChordalGraphs.reframe_path, he]
  simp [build, Function.comp_def]

end Emit

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
