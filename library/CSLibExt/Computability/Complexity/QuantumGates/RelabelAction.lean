/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.GateRelabel
public import CSLibExt.Computability.Complexity.QuantumGates.GateAction
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Action of relabeled gates

A gate list on `n` qubits relabeled by a position map `π`, injective on `{0, …, n - 1}` with values
below `N`, acts on an `N`-qubit register fiberwise: on the bits at positions `π 0, …, π (n - 1)`
it acts as the original list, and every other bit is a spectator. `relabelView` reads those bits
as an `n`-qubit index, `relabelInsert` writes them back. Positions need not be increasing; gates
whose qubits change order are the swap-conjugated encodings of `relabelGate`. A family of views
whose positions cover the register with matching qubit count is a bijection of basis indices.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Chapter 4 (quantum circuits on subsets of qubits).
-/

@[expose] public section

open Cslib.Complexity.Classes
namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

private theorem qBit_eq_symm_apply {N : ℕ} (w : Fin (2 ^ N)) {q : ℕ}
    (hq : q < N) :
    qBit q w.val = finFunctionFinEquiv.symm w ⟨q, hq⟩ := by
  apply Fin.ext
  show w.val / 2 ^ q % 2 = (finFunctionFinEquiv.symm w ⟨q, hq⟩).val
  exact (finFunctionFinEquiv_symm_apply_val w ⟨q, hq⟩).symm

/-- **Bits past the register width are zero.** For a basis index $w$ of $N$ qubits and a
position $p \ge N$, bit $p$ of $w$ is $0$.

Source: derived here. -/
theorem qBit_eq_zero_of_le {N : ℕ} (w : Fin (2 ^ N)) {p : ℕ}
    (hp : N ≤ p) :
    qBit p w.val = 0 := by
  have hpow : 2 ^ N ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hlt : w.val < 2 ^ p := lt_of_lt_of_le w.is_lt hpow
  have h0 : w.val / 2 ^ p % 2 = 0 := by
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  exact Fin.ext h0

/-- The `n`-qubit index whose bit `q` is bit `π q` of `u`. -/

def relabelView (n : ℕ) (π : ℕ → ℕ) {N : ℕ} (u : Fin (2 ^ N)) : Fin (2 ^ n) :=
  finFunctionFinEquiv fun q : Fin n => qBit (π q.val) u.val

theorem qBit_relabelView (n : ℕ) (π : ℕ → ℕ) {N : ℕ} (u : Fin (2 ^ N)) {q : ℕ} (hq : q < n) :
    qBit q (relabelView n π u).val = qBit (π q) u.val := by
  have hbridge := qBit_eq_symm_apply (relabelView n π u) hq
  rw [hbridge]
  exact congrFun (Equiv.symm_apply_apply finFunctionFinEquiv
    (fun q : Fin n => qBit (π q.val) u.val)) ⟨q, hq⟩

/-- The index built from `u`, defined per destination bit: for each `p < N`, pick
a preimage `q < n` of `p` under `π` when one exists and take bit `q` of `s`,
otherwise keep bit `p` of `u`. When `π` is injective on `q < n` and `π q < N`
for those `q`, this is exact replacement (`qBit_relabelInsert_self`); a
destination at or beyond `N` cannot be stored. -/
noncomputable def relabelInsert (n : ℕ) (π : ℕ → ℕ) {N : ℕ} (s : Fin (2 ^ n))
    (u : Fin (2 ^ N)) : Fin (2 ^ N) :=
  finFunctionFinEquiv fun p : Fin N =>
    if h : ∃ q : Fin n, π q.val = p.val then qBit h.choose.val s.val else qBit p.val u.val

/-- Applying `finFunctionFinEquiv.symm` at `p < N` to an insertion evaluates the
insertion function at `p`. -/
private theorem symm_relabelInsert_apply {n N : ℕ} (π : ℕ → ℕ) (s : Fin (2 ^ n))
    (w : Fin (2 ^ N)) {p : ℕ} (hp : p < N) :
    (finFunctionFinEquiv.symm (relabelInsert n π s w)) ⟨p, hp⟩ =
      (if h : ∃ q : Fin n, π q.val = (⟨p, hp⟩ : Fin N).val then qBit h.choose.val s.val
        else qBit (⟨p, hp⟩ : Fin N).val w.val) :=
  congrFun (Equiv.symm_apply_apply finFunctionFinEquiv _) _

theorem qBit_relabelInsert_self {n N : ℕ} {π : ℕ → ℕ}
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b) (hπ : ∀ a, a < n → π a < N)
    (s : Fin (2 ^ n)) (u : Fin (2 ^ N)) {q : ℕ} (hq : q < n) :
    qBit (π q) (relabelInsert n π s u).val = qBit q s.val := by
  have hbridge := qBit_eq_symm_apply (relabelInsert n π s u) (hπ q hq)
  rw [hbridge]
  have hsymm := symm_relabelInsert_apply π s u (hπ q hq)
  rw [hsymm]
  have hpos : ∃ q' : Fin n, π q'.val = (⟨π q, hπ q hq⟩ : Fin N).val := ⟨⟨q, hq⟩, rfl⟩
  rw [dite_eq_left hpos]
  have hspec := hpos.choose_spec
  have hceq : hpos.choose.val = q := by
    by_contra hne
    exact hinj _ _ hpos.choose.is_lt hq hne hspec
  rw [hceq]

theorem qBit_relabelInsert_of_forall_ne {n N : ℕ} {π : ℕ → ℕ} (s : Fin (2 ^ n))
    (u : Fin (2 ^ N)) {p : ℕ} (hp : ∀ q, q < n → π q ≠ p) :
    qBit p (relabelInsert n π s u).val = qBit p u.val := by
  rcases lt_or_ge p N with hpN | hpN
  · have hbridge := qBit_eq_symm_apply (relabelInsert n π s u) hpN
    rw [hbridge]
    have hsymm := symm_relabelInsert_apply π s u hpN
    rw [hsymm]
    have hneg : ¬∃ q' : Fin n, π q'.val = (⟨p, hpN⟩ : Fin N).val := by
      rintro ⟨q', hq'⟩
      exact hp _ q'.is_lt hq'
    rw [dite_eq_right hneg]
  · rw [qBit_eq_zero_of_le (relabelInsert n π s u) hpN, qBit_eq_zero_of_le u hpN]

theorem relabelView_relabelInsert {n N : ℕ} {π : ℕ → ℕ}
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b) (hπ : ∀ a, a < n → π a < N)
    (s : Fin (2 ^ n)) (u : Fin (2 ^ N)) :
    relabelView n π (relabelInsert n π s u) = s := by
  apply fin_eq_of_qBit_eq
  intro q _
  rcases lt_or_ge q n with hqn | hqn
  · rw [qBit_relabelView n π _ hqn, qBit_relabelInsert_self hinj hπ _ _ hqn]
  · rw [qBit_eq_zero_of_le (relabelView n π (relabelInsert n π s u)) hqn,
      qBit_eq_zero_of_le s hqn]

theorem relabelInsert_relabelView (n : ℕ) (π : ℕ → ℕ) {N : ℕ} (u : Fin (2 ^ N)) :
    relabelInsert n π (relabelView n π u) u = u := by
  apply fin_eq_of_qBit_eq
  intro p _
  rcases lt_or_ge p N with hpN | hpN
  · by_cases hex : ∃ q : Fin n, π q.val = (⟨p, hpN⟩ : Fin N).val
    · have hbridge := qBit_eq_symm_apply (relabelInsert n π (relabelView n π u) u) hpN
      rw [hbridge]
      have hsymm := symm_relabelInsert_apply π (relabelView n π u) u hpN
      rw [hsymm, dite_eq_left hex]
      have hT1 := qBit_relabelView n π (u := u) (hq := hex.choose.is_lt)
      rw [hT1, hex.choose_spec]
    · have hne : ∀ q, q < n → π q ≠ p := fun q hq hcon => hex ⟨⟨q, hq⟩, hcon⟩
      exact qBit_relabelInsert_of_forall_ne _ _ hne
  · rw [qBit_eq_zero_of_le (relabelInsert n π (relabelView n π u) u) hpN,
      qBit_eq_zero_of_le u hpN]

theorem relabelInsert_relabelInsert (n : ℕ) (π : ℕ → ℕ) {N : ℕ} (s s' : Fin (2 ^ n))
    (u : Fin (2 ^ N)) :
    relabelInsert n π s (relabelInsert n π s' u) = relabelInsert n π s u := by
  apply fin_eq_of_qBit_eq
  intro p _
  by_cases hex : ∃ q : Fin n, π q.val = p
  · rcases lt_or_ge p N with hpN | hpN
    · have hexN : ∃ q : Fin n, π q.val = (⟨p, hpN⟩ : Fin N).val := hex
      have hbL := qBit_eq_symm_apply (relabelInsert n π s (relabelInsert n π s' u)) hpN
      have hbR := qBit_eq_symm_apply (relabelInsert n π s u) hpN
      rw [hbL, hbR]
      have hsL := symm_relabelInsert_apply π s (relabelInsert n π s' u) hpN
      have hsR := symm_relabelInsert_apply π s u hpN
      rw [hsL, hsR, dite_eq_left hexN, dite_eq_left hexN]
    · rw [qBit_eq_zero_of_le (relabelInsert n π s (relabelInsert n π s' u)) hpN,
        qBit_eq_zero_of_le (relabelInsert n π s u) hpN]
  · have hne : ∀ q, q < n → π q ≠ p := fun q hq hcon => hex ⟨⟨q, hq⟩, hcon⟩
    rw [qBit_relabelInsert_of_forall_ne _ _ hne, qBit_relabelInsert_of_forall_ne _ _ hne,
      qBit_relabelInsert_of_forall_ne _ _ hne]

/-- Writing at positions disjoint from those of `π'` does not change the `π'` view. -/
theorem relabelView_relabelInsert_of_disjoint {n n' N : ℕ} {π π' : ℕ → ℕ}
    (hdisj : ∀ q q', q < n → q' < n' → π q ≠ π' q') (s : Fin (2 ^ n)) (u : Fin (2 ^ N)) :
    relabelView n' π' (relabelInsert n π s u) = relabelView n' π' u := by
  apply fin_eq_of_qBit_eq
  intro q' _
  rcases lt_or_ge q' n' with hq' | hq'
  · have hne : ∀ q, q < n → π q ≠ π' q' := fun q hq hcon => hdisj q q' hq hq' hcon
    rw [qBit_relabelView n' π' _ hq', qBit_relabelView n' π' _ hq',
      qBit_relabelInsert_of_forall_ne _ _ hne]
  · rw [qBit_eq_zero_of_le (relabelView n' π' (relabelInsert n π s u)) hq',
      qBit_eq_zero_of_le (relabelView n' π' u) hq']

private theorem gateMatrix_apply {N : ℕ} (g : QGate) (s t : Fin (2 ^ N)) :
    gateMatrix N g s t =
      if ∀ k : Fin N, k.val ≠ g.1 → k.val ≠ g.2.1 →
          qBit k.val s.val = qBit k.val t.val
      then matrixOfEntries g.2.2 (qBit g.1 s.val, qBit g.2.1 s.val)
        (qBit g.1 t.val, qBit g.2.1 t.val)
      else 0 := rfl

/-- Outside agreement is symmetric in the two excluded positions. -/
private theorem agree_symm {N : ℕ} {u v : Fin (2 ^ N)} {x y : ℕ} :
    (∀ k : Fin N, k.val ≠ x → k.val ≠ y →
      qBit k.val u.val = qBit k.val v.val) ↔
    (∀ k : Fin N, k.val ≠ y → k.val ≠ x →
      qBit k.val u.val = qBit k.val v.val) := by
  constructor <;> intro h k h1 h2 <;> exact h k h2 h1

/-- An index agreeing with `u` outside `π a` and `π b` is the insertion of its
own view into `u`; uses `ha : a < n`, `hb : b < n`, `hinj` and `hπ`. -/
private theorem eq_insertView_of_agree {n N : ℕ} {π : ℕ → ℕ} {a b : ℕ}
    (ha : a < n) (hb : b < n)
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b)
    (hπ : ∀ a, a < n → π a < N) (u v : Fin (2 ^ N))
    (h : ∀ k : Fin N, k.val ≠ π a → k.val ≠ π b →
      qBit k.val u.val = qBit k.val v.val) :
    v = relabelInsert n π (relabelView n π v) u := by
  apply fin_eq_of_qBit_eq
  intro j hjN
  by_cases hmem : ∃ c ∈ Finset.range n, π c = j
  · obtain ⟨c, hcr, hce⟩ := hmem
    have hc : c < n := Finset.mem_range.mp hcr
    have e1 : qBit c (relabelView n π v).val = qBit (π c) v.val :=
      qBit_relabelView n π v hc
    have e2 : qBit (π c)
        (relabelInsert n π (relabelView n π v) u).val =
        qBit c (relabelView n π v).val :=
      qBit_relabelInsert_self hinj hπ (relabelView n π v) u hc
    rw [← hce]
    exact e1.symm.trans e2.symm
  · have hjmem : ∀ a, a < n → π a ≠ j := by
      intro c hc heq
      exact hmem ⟨c, Finset.mem_range.mpr hc, heq⟩
    have e1 : qBit j (relabelInsert n π (relabelView n π v) u).val =
        qBit j u.val :=
      qBit_relabelInsert_of_forall_ne (relabelView n π v) u hjmem
    have hja : j ≠ π a := fun heq => hjmem a ha heq.symm
    have hjb : j ≠ π b := fun heq => hjmem b hb heq.symm
    have e2 : qBit j u.val = qBit j v.val := h ⟨j, hjN⟩ hja hjb
    exact e2.symm.trans e1.symm

/-- Insertion preserves outside agreement: the insertion agrees with `u`
outside `π a`, `π b` iff the source agrees with the view of `u` outside `a`,
`b`; uses `ha`, `hb`, `hinj` and `hπ`. -/
private theorem agree_insert_iff {n N : ℕ} {π : ℕ → ℕ} {a b : ℕ}
    (ha : a < n) (hb : b < n)
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b)
    (hπ : ∀ a, a < n → π a < N) (s : Fin (2 ^ n)) (u : Fin (2 ^ N)) :
    (∀ k : Fin N, k.val ≠ π a → k.val ≠ π b →
      qBit k.val u.val = qBit k.val (relabelInsert n π s u).val) ↔
    (∀ c : Fin n, c.val ≠ a → c.val ≠ b →
      qBit c.val (relabelView n π u).val = qBit c.val s.val) := by
  constructor
  · intro h c hc1 hc2
    have hc : c.val < n := c.is_lt
    have hπc : π c.val < N := hπ c.val hc
    have hca : π c.val ≠ π a := hinj c.val a hc ha hc1
    have hcb : π c.val ≠ π b := hinj c.val b hc hb hc2
    have e1 : qBit c.val (relabelView n π u).val = qBit (π c.val) u.val :=
      qBit_relabelView n π u hc
    have e2 : qBit (π c.val) u.val =
        qBit (π c.val) (relabelInsert n π s u).val :=
      h ⟨π c.val, hπc⟩ hca hcb
    have e3 : qBit (π c.val) (relabelInsert n π s u).val =
        qBit c.val s.val :=
      qBit_relabelInsert_self hinj hπ s u hc
    exact e1.trans (e2.trans e3)
  · intro h j hj1 hj2
    by_cases hmem : ∃ c ∈ Finset.range n, π c = j.val
    · obtain ⟨c, hcr, hce⟩ := hmem
      have hc : c < n := Finset.mem_range.mp hcr
      have hca : c ≠ a := by
        intro heq
        rw [heq] at hce
        exact hj1 hce.symm
      have hcb : c ≠ b := by
        intro heq
        rw [heq] at hce
        exact hj2 hce.symm
      have e1 : qBit c (relabelView n π u).val = qBit c s.val :=
        h ⟨c, hc⟩ hca hcb
      have e2 : qBit c (relabelView n π u).val = qBit (π c) u.val :=
        qBit_relabelView n π u hc
      have e3 : qBit (π c) (relabelInsert n π s u).val = qBit c s.val :=
        qBit_relabelInsert_self hinj hπ s u hc
      rw [← hce]
      exact (e2.symm.trans e1).trans e3.symm
    · have hjmem : ∀ a, a < n → π a ≠ j.val := by
        intro c hc heq
        exact hmem ⟨c, Finset.mem_range.mpr hc, heq⟩
      rw [qBit_relabelInsert_of_forall_ne s u hjmem]

/-- The relabeled gate matrix in normal form: agreement outside the relabeled
positions with the original entry matrix at the extracted bits. -/
private theorem gateMatrix_relabel_normalized {N : ℕ} {π : ℕ → ℕ} {g : QGate}
    (u w : Fin (2 ^ N)) :
    gateMatrix N (relabelGate π g) u w =
      if ∀ k : Fin N, k.val ≠ π g.1 → k.val ≠ π g.2.1 →
          qBit k.val u.val = qBit k.val w.val
      then matrixOfEntries g.2.2 (qBit (π g.1) u.val, qBit (π g.2.1) u.val)
        (qBit (π g.1) w.val, qBit (π g.2.1) w.val)
      else 0 := by
  by_cases hord : π g.1 < π g.2.1
  · have hg1 : (relabelGate π g).1 = π g.1 := by
      unfold relabelGate
      rw [ite_eq_left hord]
    have hg2 : (relabelGate π g).2.1 = π g.2.1 := by
      unfold relabelGate
      rw [ite_eq_left hord]
    have hg3 : (relabelGate π g).2.2 = g.2.2 := by
      unfold relabelGate
      rw [ite_eq_left hord]
    rw [gateMatrix_apply, hg1, hg2, hg3]
  · have hg1 : (relabelGate π g).1 = π g.2.1 := by
      unfold relabelGate
      rw [ite_eq_right hord]
    have hg2 : (relabelGate π g).2.1 = π g.1 := by
      unfold relabelGate
      rw [ite_eq_right hord]
    have hg3 : (relabelGate π g).2.2 = swapConjEntries g.2.2 := by
      unfold relabelGate
      rw [ite_eq_right hord]
    have hiff : (∀ k : Fin N, k.val ≠ π g.2.1 → k.val ≠ π g.1 →
        qBit k.val u.val = qBit k.val w.val) ↔
        (∀ k : Fin N, k.val ≠ π g.1 → k.val ≠ π g.2.1 →
          qBit k.val u.val = qBit k.val w.val) :=
      agree_symm
    rw [gateMatrix_apply, hg1, hg2, hg3, matrixOfEntries_swapConjEntries]
    by_cases hc : ∀ k : Fin N, k.val ≠ π g.2.1 → k.val ≠ π g.1 →
        qBit k.val u.val = qBit k.val w.val
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      simp only [Matrix.submatrix_apply, Prod.swap_prod_mk]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

/-- **Fiberwise gate action.** A relabeled well-formed gate acts on the fiber
of `u` as the original gate on the view of `u`. This requires `π` to send the
first `n` wires to distinct positions below `N` (not enforced by the type `ℕ → ℕ`). -/
theorem applyGate_relabelGate {n N : ℕ} {π : ℕ → ℕ} {g : QGate} (hg : QGateWellFormed n g)
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b) (hπ : ∀ a, a < n → π a < N)
    (Ψ : Fin (2 ^ N) → ℂ) (u : Fin (2 ^ N)) :
    applyGate N (relabelGate π g) Ψ u =
      applyGate n g (fun s => Ψ (relabelInsert n π s u)) (relabelView n π u) := by
  have h12 : g.1 < g.2.1 := hg.1
  have hbN : g.2.1 < n := hg.2.1
  have haN : g.1 < n := lt_trans h12 hbN
  have hab : g.1 ≠ g.2.1 := ne_of_lt h12
  have hne : π g.1 ≠ π g.2.1 := hinj g.1 g.2.1 haN hbN hab
  have hπa : π g.1 < N := hπ g.1 haN
  have hπb : π g.2.1 < N := hπ g.2.1 hbN
  have hg' : QGateWellFormed N (relabelGate π g) :=
    qGateWellFormed_relabelGate hg hne hπa hπb
  have eLHS : applyGate N (relabelGate π g) Ψ u =
      ∑ v, gateMatrix N (relabelGate π g) u v * Ψ v := by
    rw [applyGate_eq_gateMatrix_mulVec hg', Matrix.mulVec_apply_eq_sum]
  have eRHS : applyGate n g (fun s => Ψ (relabelInsert n π s u))
      (relabelView n π u) =
      ∑ s, gateMatrix n g (relabelView n π u) s * Ψ (relabelInsert n π s u) := by
    rw [applyGate_eq_gateMatrix_mulVec hg, Matrix.mulVec_apply_eq_sum]
  rw [eLHS, eRHS]
  have hInj : Function.Injective
      (fun s : Fin (2 ^ n) => relabelInsert n π s u) := by
    intro s₁ s₂ h
    have e1 := congrArg (relabelView n π) h
    have r1 : relabelView n π (relabelInsert n π s₁ u) = s₁ :=
      relabelView_relabelInsert hinj hπ s₁ u
    have r2 : relabelView n π (relabelInsert n π s₂ u) = s₂ :=
      relabelView_relabelInsert hinj hπ s₂ u
    rw [r1, r2] at e1
    exact e1
  have hvan : ∀ v : Fin (2 ^ N),
      v ∉ Finset.image (fun s => relabelInsert n π s u) Finset.univ →
      gateMatrix N (relabelGate π g) u v * Ψ v = 0 := by
    intro v hv
    have hne' : v ≠ relabelInsert n π (relabelView n π v) u := by
      intro heq
      exact hv (Finset.mem_image.mpr
        ⟨relabelView n π v, Finset.mem_univ _, heq.symm⟩)
    have hnagree : ¬ ∀ k : Fin N, k.val ≠ π g.1 → k.val ≠ π g.2.1 →
        qBit k.val u.val = qBit k.val v.val := by
      intro hag
      exact hne' (eq_insertView_of_agree haN hbN hinj hπ u v hag)
    rw [gateMatrix_relabel_normalized, ite_eq_right hnagree, zero_mul]
  have hsub : (∑ v, gateMatrix N (relabelGate π g) u v * Ψ v) =
      ∑ v ∈ Finset.image (fun s => relabelInsert n π s u) Finset.univ,
        gateMatrix N (relabelGate π g) u v * Ψ v := by
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hvan v hv)]
  rw [hsub, Finset.sum_image hInj.injOn]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [gateMatrix_relabel_normalized, gateMatrix_apply]
  have hiff := agree_insert_iff haN hbN hinj hπ s u
  by_cases hc : ∀ k : Fin N, k.val ≠ π g.1 → k.val ≠ π g.2.1 →
      qBit k.val u.val = qBit k.val (relabelInsert n π s u).val
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    congr 1
    rw [qBit_relabelView n π u haN, qBit_relabelView n π u hbN,
      qBit_relabelInsert_self hinj hπ s u haN,
      qBit_relabelInsert_self hinj hπ s u hbN]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]


/-- **Fiberwise circuit action**, for every state, entangled across the fiber
or not, when `π` sends the first `n` wires to distinct positions below `N`
(not enforced by the type `ℕ → ℕ`) and every gate in the list is well-formed
on `n` qubits. -/
theorem applyCircuit_map_relabelGate {n N : ℕ} {π : ℕ → ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed n g)
    (hinj : ∀ a b, a < n → b < n → a ≠ b → π a ≠ π b) (hπ : ∀ a, a < n → π a < N)
    (Ψ : Fin (2 ^ N) → ℂ) (u : Fin (2 ^ N)) :
    applyCircuit N (gs.map (relabelGate π)) Ψ u =
      applyCircuit n gs (fun s => Ψ (relabelInsert n π s u)) (relabelView n π u) := by
  induction gs generalizing Ψ with
  | nil =>
      rw [List.map_nil]
      unfold applyCircuit
      rw [List.foldl_nil, List.foldl_nil]
      show Ψ u = Ψ (relabelInsert n π (relabelView n π u) u)
      rw [relabelInsert_relabelView]
  | cons g gs' ih =>
      have hg : QGateWellFormed n g := hgs g List.mem_cons_self
      have hgs' : ∀ g' ∈ gs', QGateWellFormed n g' :=
        fun g' hm => hgs g' (List.mem_cons_of_mem g hm)
      have eL : applyCircuit N ((g :: gs').map (relabelGate π)) Ψ =
          applyCircuit N (gs'.map (relabelGate π))
            (applyGate N (relabelGate π g) Ψ) := by
        rw [List.map_cons]
        unfold applyCircuit
        rw [List.foldl_cons]
      have eR : applyCircuit n (g :: gs')
          (fun s => Ψ (relabelInsert n π s u)) =
          applyCircuit n gs'
            (applyGate n g (fun s => Ψ (relabelInsert n π s u))) := by
        unfold applyCircuit
        rw [List.foldl_cons]
      rw [eL, eR, ih hgs' (applyGate N (relabelGate π g) Ψ)]
      have hfib : (fun s => applyGate N (relabelGate π g) Ψ
          (relabelInsert n π s u)) =
          applyGate n g (fun s => Ψ (relabelInsert n π s u)) := by
        funext s
        rw [applyGate_relabelGate hg hinj hπ Ψ (relabelInsert n π s u),
          relabelView_relabelInsert hinj hπ]
        congr 1
        funext s'
        rw [relabelInsert_relabelInsert]
      rw [hfib]

/-- **Register layout.** Views of `k` position maps on `n` qubits and one on `R` qubits that
together cover `{0, …, N - 1}` with `N = k * n + R` form a bijection of basis indices. -/
theorem bijective_relabelView_family {k n R N : ℕ} (π : Fin k → ℕ → ℕ) (ρ : ℕ → ℕ)
    (hcover : ∀ p, p < N → (∃ i : Fin k, ∃ q, q < n ∧ π i q = p) ∨ ∃ r, r < R ∧ ρ r = p)
    (hN : N = k * n + R) :
    Function.Bijective fun u : Fin (2 ^ N) =>
      ((fun i => relabelView n (π i) u), relabelView R ρ u) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u v huv
    simp only [Prod.mk.injEq] at huv
    obtain ⟨hfun, hρ⟩ := huv
    apply fin_eq_of_qBit_eq
    intro p hp
    rcases hcover p hp with ⟨i, q, hq, hπ⟩ | ⟨r, hr, hρ'⟩
    · have h1 : relabelView n (π i) u = relabelView n (π i) v :=
        congrFun hfun i
      calc qBit p u.val = qBit (π i q) u.val := by rw [hπ]
        _ = qBit q (relabelView n (π i) u).val :=
          (qBit_relabelView n (π i) u hq).symm
        _ = qBit q (relabelView n (π i) v).val := by rw [h1]
        _ = qBit (π i q) v.val := qBit_relabelView n (π i) v hq
        _ = qBit p v.val := by rw [hπ]
    · calc qBit p u.val = qBit (ρ r) u.val := by rw [hρ']
        _ = qBit r (relabelView R ρ u).val :=
          (qBit_relabelView R ρ u hr).symm
        _ = qBit r (relabelView R ρ v).val := by rw [hρ]
        _ = qBit (ρ r) v.val := qBit_relabelView R ρ v hr
        _ = qBit p v.val := by rw [hρ']
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
    rw [hN, pow_add, ← pow_mul, mul_comm k n]


end Cslib.Complexity.Classes.QuantumGates
