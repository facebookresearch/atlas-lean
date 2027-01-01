/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterMachineHalting
public import MathlibExt.GroupTheory.WordProblemSolvableShared
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group
import Mathlib.Computability.Primrec.List

/-!
# Group encodings of counter programs

A finite family of local identities suffices for invariance under every step, provided that
the state elements lie in an abelian normal subgroup and different register actions commute.
-/

@[expose] public section

namespace CounterGroup

open Cslib.Decidability
open MathlibExt.GroupTheory.WordProblemSolvableShared

variable {G H : Type} [Group G] [Group H]

def reg : CounterInstr → ℕ
  | .inc i | .dec i | .jz i _ => i

def axes (p : List CounterInstr) := (0 :: p.map reg).dedup

theorem mem_axes {p : List CounterInstr} {j : ℕ} {a : CounterInstr} (h : p[j]? = some a) :
    reg a ∈ axes p := by
  simp only [axes, List.mem_dedup, List.mem_cons]
  exact Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h))

structure Tape (G : Type) where
  q : ℕ → G
  t : ℕ → G
  u : ℕ → G
  c : ℕ → G

def diff (a b x : G) := MulAut.conj a x * (MulAut.conj b x)⁻¹

namespace Tape

variable (A : Tape G)

def map (φ : G →* H) : Tape H :=
  ⟨φ ∘ A.q, φ ∘ A.t, φ ∘ A.u, φ ∘ A.c⟩

def tick (i : ℕ) := diff (A.t i) (A.u i)
def close (i : ℕ) := diff (A.c i) 1

def block (i n : ℕ) (x : G) := A.close i ((A.tick i)^[n] x)

def run (v : ℕ → ℕ) (l : List ℕ) (x : G) := l.foldr (fun i => A.block i (v i)) x

def encode (p : List CounterInstr) (s : CounterState) := A.run s.regs (axes p) (A.q s.pc)

def rule (j : ℕ) : CounterInstr → Prop
  | .inc i => A.q j = A.tick i (A.q (j + 1))
  | .dec i => A.close i (A.q j) = A.close i (A.q (j + 1)) ∧
      A.tick i (A.q j) = A.q (j + 1)
  | .jz i k => A.close i (A.q j) = A.close i (A.q k) ∧
      A.tick i (A.q j) = A.tick i (A.q (j + 1))

def rules (p : List CounterInstr) :=
  (∀ j a, p[j]? = some a → A.rule j a) ∧ ∀ j, p.length ≤ j → A.q j = 1

def actions (i : ℕ) : Set G := {A.t i, A.u i, A.c i, 1}

structure Independent (p : List CounterInstr) (N : Subgroup G) : Prop where
  normal : N.Normal
  abelian : ∀ x ∈ N, ∀ y ∈ N, Commute x y
  state : ∀ j, A.q j ∈ N
  separate : ∀ i ∈ axes p, ∀ j ∈ axes p, i ≠ j →
    ∀ a ∈ A.actions i, ∀ b ∈ A.actions j, Commute a b

@[simp] theorem map_diff (φ : G →* H) (a b x : G) :
    φ (diff a b x) = diff (φ a) (φ b) (φ x) := by simp [diff, MulAut.conj_apply]

theorem map_block (φ : G →* H) (i n : ℕ) (x : G) :
    φ (A.block i n x) = (A.map φ).block i n (φ x) := by
  have ht : Function.Semiconj φ (A.tick i) ((A.map φ).tick i) := by
    intro y; simp [tick, map]
  simp only [block, (ht.iterate_right n) x, close, map_diff, map_one]
  rfl

theorem map_run (φ : G →* H) (v : ℕ → ℕ) (l : List ℕ) (x : G) :
    φ (A.run v l x) = (A.map φ).run v l (φ x) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (A.map_block φ i (v i) (A.run v l x)).trans (congrArg _ ih)

theorem map_encode (φ : G →* H) (p : List CounterInstr) (s : CounterState) :
    φ (A.encode p s) = (A.map φ).encode p s := A.map_run _ _ _ _

@[simp] theorem diff_one (a b : G) : diff a b 1 = 1 := by simp [diff]

theorem halted {p : List CounterInstr} (hr : A.rules p) (s : CounterState)
    (h : p.length ≤ s.pc) : A.encode p s = 1 := by
  unfold encode
  rw [hr.2 _ h]
  induction axes p with
  | nil => rfl
  | cons i l ih =>
    change A.block i _ (A.run s.regs l 1) = 1
    rw [ih, block, tick, Function.iterate_fixed (diff_one _ _), close, diff_one]

variable {A} {p : List CounterInstr} {N : Subgroup G}

namespace Independent

variable (h : A.Independent p N)
include h

theorem mem {x : G} (hx : x ∈ N) (a b : G) : diff a b x ∈ N :=
  N.mul_mem (h.normal.conj_mem _ hx a) (N.inv_mem (h.normal.conj_mem _ hx b))

theorem mem_block {x : G} (hx : x ∈ N) (i n : ℕ) : A.block i n x ∈ N := by
  apply h.mem
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.mem ih _ _

theorem mem_run {x : G} (hx : x ∈ N) (v : ℕ → ℕ) (l : List ℕ) : A.run v l x ∈ N := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact h.mem_block ih _ _

theorem swap {i j : ℕ} (hi : i ∈ axes p) (hj : j ∈ axes p) (hne : i ≠ j)
    {a b c d x : G} (ha : a ∈ A.actions i) (hb : b ∈ A.actions i)
    (hc : c ∈ A.actions j) (hd : d ∈ A.actions j) (hx : x ∈ N) :
    diff a b (diff c d x) = diff c d (diff a b x) := by
  have move (e f : G) (he : e ∈ A.actions i) (hf : f ∈ A.actions j) :
      MulAut.conj e (MulAut.conj f x) = MulAut.conj f (MulAut.conj e x) := by
    simp only [← MulAut.mul_apply, ← map_mul, (h.separate i hi j hj hne e he f hf).eq]
  simp only [diff, map_mul, map_inv, move _ _ ha hc, move _ _ ha hd, move _ _ hb hc,
    move _ _ hb hd, mul_inv_rev, inv_inv, mul_assoc]
  have hn (e f : G) : MulAut.conj e (MulAut.conj f x) ∈ N :=
    h.normal.conj_mem _ (h.normal.conj_mem _ hx f) e
  rw [(h.abelian _ (N.inv_mem (hn d a)) _ (hn d b)).left_comm,
      (h.abelian _ (N.inv_mem (hn c b)) _ (hn d b)).left_comm,
      (h.abelian _ (N.inv_mem (hn d a)) _ (N.inv_mem (hn c b))).eq]

theorem pass {i j : ℕ} (hi : i ∈ axes p) (hj : j ∈ axes p) (hne : i ≠ j)
    {a b x : G} (ha : a ∈ A.actions i) (hb : b ∈ A.actions i) (hx : x ∈ N) (n : ℕ) :
    diff a b (A.block j n x) = A.block j n (diff a b x) := by
  have tickmem (m : ℕ) : (A.tick j)^[m] x ∈ N := by
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact h.mem ih _ _
  unfold block close
  rw [h.swap hi hj hne ha hb (by simp [actions]) (by simp [actions]) (tickmem n)]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n := n) (x := diff a b x)]
    exact (h.swap hi hj hne ha hb (by simp [actions]) (by simp [actions]) (tickmem n)).trans
      (congrArg _ ih)

theorem blocks {i j : ℕ} (hi : i ∈ axes p) (hj : j ∈ axes p) (hne : i ≠ j)
    {x : G} (hx : x ∈ N) (n m : ℕ) :
    A.block i n (A.block j m x) = A.block j m (A.block i n x) := by
  have e : (A.tick i)^[n] (A.block j m x) = A.block j m ((A.tick i)^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      apply h.pass hi hj hne (by simp [actions]) (by simp [actions]) _
      clear ih
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact h.mem ih _ _
  change A.close i _ = A.block j m (A.close i _)
  rw [e]
  apply h.pass hi hj hne (by simp [actions]) (by simp [actions]) _
  clear e
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.mem ih _ _

theorem extract {i : ℕ} (hi : i ∈ axes p) {x : G} (hx : x ∈ N) (v : ℕ → ℕ)
    {l : List ℕ} (hl : l ⊆ axes p) (hd : l.Nodup) (hm : i ∈ l) :
    A.run v l x = A.run v (l.erase i) (A.block i (v i) x) := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    obtain ⟨hne, hd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [List.erase_cons_head]
      have sub := List.cons_subset.mp hl |>.2
      clear * - h hi hx sub hne v
      induction l with
      | nil => rfl
      | cons k l ih =>
        obtain ⟨hk, sub⟩ := List.cons_subset.mp sub
        simp only [List.mem_cons, not_or] at hne
        change A.block _ _ (A.block k _ (A.run v l x)) = A.block k _ (A.run v l _)
        rw [h.blocks hi hk hne.1 (h.mem_run hx _ _)]
        exact congrArg (A.block k (v k)) (ih hne.2 sub)
    · have hij : j ≠ i := fun e => hne (e ▸ hm)
      rw [List.erase_cons_tail (by simpa using hij : ¬(j == i) = true)]
      exact congrArg (A.block j (v j)) (ih (List.cons_subset.mp hl).2 hd hm)

theorem agree {i : ℕ} (hi : i ∈ axes p) {v w : ℕ → ℕ} {j k : ℕ}
    (hv : ∀ r, r ≠ i → v r = w r)
    (he : A.block i (v i) (A.q j) = A.block i (w i) (A.q k)) :
    A.encode p ⟨j, v⟩ = A.encode p ⟨k, w⟩ := by
  have hd : (axes p).Nodup := List.nodup_dedup _
  unfold encode
  rw [h.extract hi (h.state j) v (List.Subset.refl _) hd hi,
    h.extract hi (h.state k) w (List.Subset.refl _) hd hi, he]
  have hn : i ∉ (axes p).erase i := by simp [hd.mem_erase_iff]
  generalize (axes p).erase i = l at hn ⊢
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.mem_cons, not_or] at hn
    change A.block r (v r) (A.run v l _) = A.block r (w r) (A.run w l _)
    rw [hv r (Ne.symm hn.1), ih hn.2]

theorem step (hr : A.rules p) (s : CounterState) (hs : s.pc < p.length) :
    A.encode p s = A.encode p (counterStep p s) := by
  obtain ⟨j, v⟩ := s
  change j < p.length at hs
  obtain ⟨a, ha⟩ : ∃ a, p[j]? = some a := ⟨p[j], List.getElem?_eq_getElem hs⟩
  have hi := mem_axes ha
  have e := hr.1 _ _ ha
  simp only [counterStep, ha]
  cases a with
  | inc i =>
    apply h.agree hi (fun r hri => (Function.update_of_ne hri _ _).symm)
    simp only [reg, Function.update_self, block, Function.iterate_succ_apply]
    rw [show A.q j = _ from e]
  | dec i =>
    apply h.agree hi (fun r hri => (Function.update_of_ne hri _ _).symm)
    simp only [reg, Function.update_self, block]
    rcases Nat.eq_zero_or_pos (v i) with hz | hz
    · rw [hz]; exact e.1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
      rw [hm, Nat.succ_sub_one, Function.iterate_succ_apply, e.2]
  | jz i k =>
    apply h.agree hi (fun _ _ => rfl)
    simp only [reg, block]
    split
    next hz => rw [hz]; exact e.1
    next hn =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hm, Function.iterate_succ_apply, Function.iterate_succ_apply, e.2]

end Independent

private theorem primrec_diff {n : ℕ} (a b : FreeGroup (Fin n)) :
    ∃ d : Word n → Word n, Primrec d ∧ ∀ w, FreeGroup.mk (d w) = diff a b (FreeGroup.mk w) := by
  classical
  have inv : Primrec (FreeGroup.invRev : Word n → Word n) := by
    refine Primrec.list_reverse.comp (Primrec.list_map Primrec.id ?_)
    exact (Primrec.dom_finite fun g : Fin n × Bool => (g.1, !g.2)).comp₂ Primrec₂.right
  let conj (g : FreeGroup (Fin n)) (w : Word n) := g.toWord ++ w ++ g⁻¹.toWord
  have hc (g) : Primrec (conj g) := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const _) Primrec.id) (Primrec.const _)
  refine ⟨fun w => conj a w ++ FreeGroup.invRev (conj b w),
    Primrec.list_append.comp (hc a) (inv.comp (hc b)), fun w => ?_⟩
  simp only [conj, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord, diff,
    MulAut.conj_apply]

theorem initial_words {n : ℕ} (B : Tape (FreeGroup (Fin n))) (prog : List CounterInstr) :
    ∃ f : ℕ → Word n, Computable f ∧ ∀ x, FreeGroup.mk (f x) = B.encode prog (counterInit [x]) := by
  classical
  suffices ∀ l : List ℕ, ∃ f : ℕ → Word n, Primrec f ∧
      ∀ x, FreeGroup.mk (f x) = B.run (counterInit [x]).regs l (B.q 0) by
    obtain ⟨f, hf, he⟩ := this (axes prog)
    exact ⟨f, hf.to_comp, he⟩
  intro l
  induction l with
  | nil => exact ⟨fun _ => (B.q 0).toWord, Primrec.const _, fun _ => FreeGroup.mk_toWord⟩
  | cons i l ih =>
    obtain ⟨f, hf, he⟩ := ih
    obtain ⟨d, hd, ed⟩ := primrec_diff (B.t i) (B.u i)
    obtain ⟨c, hc, ec⟩ := primrec_diff (B.c i) 1
    have hv : Primrec fun x => (counterInit [x]).regs i := by
      cases i with
      | zero => exact Primrec.id
      | succ i => simpa [counterInit, List.getD] using (Primrec.const (α := ℕ) (0 : ℕ))
    refine ⟨fun x => c (d^[(counterInit [x]).regs i] (f x)),
      hc.comp (Primrec.nat_iterate hv hf (hd.comp₂ Primrec₂.right)), fun x => ?_⟩
    have hsc : Function.Semiconj FreeGroup.mk d (B.tick i) := ed
    rw [ec, (hsc.iterate_right _) _, he]
    rfl

end Tape

end CounterGroup
