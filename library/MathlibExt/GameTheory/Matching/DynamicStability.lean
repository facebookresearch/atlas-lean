/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Dynamic stability

Doval's dynamically stable matchings of two-sided dynamic markets, where agents arrive over time,
match one to one and irreversibly, and discount their utilities. The helpers state the economies,
their matchings, the agents' payoffs, the conjectures and the conditions (D1)–(D3).

`MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v` builds the family of
dynamically stable matchings by recursion on the length of the economy, for any discount factors
and every economy. The wanted definition
`MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability` also takes the source's setting,
finitely many agents on each side and discount factors in `[0, 1]`, and asks the characterization
only of economies whose arrivals are pairwise disjoint; it is that construction.

## References

- [L. Doval, *Dynamically stable matching* (§§2–3)][doval2022dynamically]
-/

@[expose] public section

namespace MathlibExt.GameTheory.DynamicStabilityWanted

/-- **Economy of length $T$.** Two sequences $(A_1, \dots, A_T)$ and $(B_1, \dots, B_T)$ of finite
sets of side-$A$ and side-$B$ agents, the arrivals of each period, with $A_t$ and $B_t$ stored at
index $t - 1$. Disjointness of the arrivals is not required here; it is a separate condition.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 691. -/
structure DynEcon (A B : Type*) (T : ℕ) where
  Aarr : Fin T → Finset A
  Barr : Fin T → Finset B

attribute [nolint docBlame] DynEcon.Aarr DynEcon.Barr

/-- **Side-$A$ arrivals through period $t$.** $\mathbf A_t = A_1 \cup \dots \cup A_t$, the union of
the side-$A$ arrivals of the periods $s \le t$ among $1, \dots, T$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 691. -/
def DynEcon.cumA {A B : Type*} [DecidableEq A] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset A :=
  Finset.univ.biUnion (fun i : Fin T => if i.val < t then E.Aarr i else ∅)

/-- **Side-$B$ arrivals through period $t$.** $\mathbf B_t = B_1 \cup \dots \cup B_t$, the union of
the side-$B$ arrivals of the periods $s \le t$ among $1, \dots, T$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 691. -/
def DynEcon.cumB {A B : Type*} [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset B :=
  Finset.univ.biUnion (fun i : Fin T => if i.val < t then E.Barr i else ∅)

/-- **Agents arrived through period $t$.** $\mathbf A_t \cup \mathbf B_t$, as a set of agents of the
disjoint union of the two sides.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 691. -/
def DynEcon.arrived {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) : Finset (A ⊕ B) :=
  (E.cumA t).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (E.cumB t).map ⟨Sum.inr, Sum.inr_injective⟩

/-- **Period-$t$ matching.** A map $f$ on the agents of both sides such that
$f(a) \in \{a\} \cup \mathbf B_t$ for every $a \in \mathbf A_t$, $f(b) \in \mathbf A_t \cup \{b\}$
for every $b \in \mathbf B_t$, $f(f(k)) = k$ for every $k \in \mathbf A_t \cup \mathbf B_t$, and
$f(k) = k$ for every agent $k$ not in $\mathbf A_t \cup \mathbf B_t$. The source's map is defined on
$\mathbf A_t \cup \mathbf B_t$ only; here it is defined on all agents and is the identity off the
arrived ones.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 1,
p. 691. -/
def IsPeriodMatching {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (t : ℕ) (f : A ⊕ B → A ⊕ B) : Prop :=
  (∀ a : A, a ∈ E.cumA t →
    f (Sum.inl a) = Sum.inl a ∨
    ∃ b : B, b ∈ E.cumB t ∧ f (Sum.inl a) = Sum.inr b) ∧
  (∀ b : B, b ∈ E.cumB t →
    f (Sum.inr b) = Sum.inr b ∨
    ∃ a : A, a ∈ E.cumA t ∧ f (Sum.inr b) = Sum.inl a) ∧
  (∀ k, k ∈ E.arrived t → f (f k) = k) ∧
  (∀ k, k ∉ E.arrived t → f k = k)

/-- **Matching.** A tuple $m = (m_1, \dots, m_T)$, with $m_t$ stored at index $t - 1$, such that
each $m_t$ is a period-$t$ matching, and irreversible: for all periods $s \le r$ and every agent $k$
of either side, if $m_s(k) \ne k$ then $m_r(k) = m_s(k)$. The source states irreversibility for side
$A$; here it is stated for both sides.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definitions 1 and
2, p. 691. -/
structure DynMatching {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) where
  toFun : Fin T → (A ⊕ B → A ⊕ B)
  period_ok : ∀ i : Fin T, IsPeriodMatching E (i.val + 1) (toFun i)
  irreversible : ∀ (i j : Fin T) (k : A ⊕ B),
    i.val ≤ j.val → toFun i k ≠ k → toFun j k = toFun i k

attribute [nolint docBlame] DynMatching.toFun

/-- **Side-$A$ agents who can match in period $t$.** For $1 \le t \le T$, the set $A(m^{t-1})$:
$A(m^0) = A_1$, and for $t \ge 2$,
$A(m^{t-1}) = \{a \in \mathbf A_{t-1} : m_{t-1}(a) = a\} \cup A_t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def availA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset A :=
  let i_arr : Fin T := ⟨t - 1, by omega⟩
  if _ : t = 1 then E.Aarr i_arr
  else
    let i_prev : Fin T := ⟨t - 2, by omega⟩
    ((E.cumA (t - 1)).filter
      (fun a => m.toFun i_prev (Sum.inl a) = Sum.inl a)) ∪ E.Aarr i_arr

/-- **Side-$B$ agents who can match in period $t$.** For $1 \le t \le T$, the set $B(m^{t-1})$:
$B(m^0) = B_1$, and for $t \ge 2$,
$B(m^{t-1}) = \{b \in \mathbf B_{t-1} : m_{t-1}(b) = b\} \cup B_t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def availB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset B :=
  let i_arr : Fin T := ⟨t - 1, by omega⟩
  if _ : t = 1 then E.Barr i_arr
  else
    let i_prev : Fin T := ⟨t - 2, by omega⟩
    ((E.cumB (t - 1)).filter
      (fun b => m.toFun i_prev (Sum.inr b) = Sum.inr b)) ∪ E.Barr i_arr

/-- **Continuation economy.** For $1 \le t \le T$, the economy $E^T_{t+1}(m^t)$ of length $T - t$
whose side-$A$ arrivals are $(A(m^t), A_{t+2}, \dots, A_T)$ and whose side-$B$ arrivals are
$(B(m^t), B_{t+2}, \dots, B_T)$; when $t = T$ it has length $0$ and no arrivals.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def contEcon {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    DynEcon A B (T - t) where
  Aarr := fun j : Fin (T - t) =>
    if _ : j.val = 0 then
      if hcont : t < T then
        availA E m (t + 1) (by omega) (by omega)
      else ∅
    else E.Aarr ⟨t + j.val, by omega⟩
  Barr := fun j : Fin (T - t) =>
    if _ : j.val = 0 then
      if hcont : t < T then
        availB E m (t + 1) (by omega) (by omega)
      else ∅
    else E.Barr ⟨t + j.val, by omega⟩

/-- **Pairwise disjoint arrivals.** $A_s \cap A_r = \emptyset$ and $B_s \cap B_r = \emptyset$ for
all periods $s \ne r$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 691. -/
def IsPairwiseDisjoint {A B : Type*} {T : ℕ} (E : DynEcon A B T) : Prop :=
  (∀ i j : Fin T, i ≠ j → Disjoint (E.Aarr i) (E.Aarr j)) ∧
  (∀ i j : Fin T, i ≠ j → Disjoint (E.Barr i) (E.Barr j))

/-- **Whether $a$ is matched in period $s$.** True exactly when $1 \le s \le T$ and $m_s(a) \ne a$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692 (the
definition of $t_m(a)$). -/
def isMatchedAtA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (a : A) (s : ℕ) : Bool :=
  if hs : s ≤ T ∧ 1 ≤ s then
    decide (m.toFun ⟨s - 1, by omega⟩ (Sum.inl a) ≠ Sum.inl a)
  else false

/-- **Whether $b$ is matched in period $s$.** True exactly when $1 \le s \le T$ and $m_s(b) \ne b$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692 (the
definition of $t_m(b)$). -/
def isMatchedAtB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (b : B) (s : ℕ) : Bool :=
  if hs : s ≤ T ∧ 1 ≤ s then
    decide (m.toFun ⟨s - 1, by omega⟩ (Sum.inr b) ≠ Sum.inr b)
  else false

/-- **First matching date $t_m(a)$.** The smallest $s$ with $t \le s \le T$ and $m_s(a) \ne a$, or
$T$ if there is none. It is defined for every side-$A$ agent and every $t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def matchTimeA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (a : A) : ℕ :=
  let S : Finset ℕ := (Finset.Icc t T).filter (fun s => isMatchedAtA E m a s)
  if h : S.Nonempty then S.min' h else T

/-- **First matching date $t_m(b)$.** The smallest $s$ with $t \le s \le T$ and $m_s(b) \ne b$, or
$T$ if there is none. It is defined for every side-$B$ agent and every $t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def matchTimeB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (b : B) : ℕ :=
  let S : Finset ℕ := (Finset.Icc t T).filter (fun s => isMatchedAtB E m b s)
  if h : S.Nonempty then S.min' h else T

/-- **Payoff $U_t(a, m)$.** For $1 \le t \le T$, $U_t(a, m) = \delta_a^{t_m(a) - t} u(a, m_T(a))$,
where $u(a, m_T(a))$ is $u(a, b)$ when $m_T(a) = b$ is a side-$B$ agent, and $0$ otherwise. It is
defined for every side-$A$ agent.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def payoffU {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (δA : A → ℝ) (u : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (a : A) : ℝ :=
  let tm := matchTimeA E m t a
  let last : Fin T := ⟨T - 1, by omega⟩
  let util : ℝ :=
    match m.toFun last (Sum.inl a) with
    | Sum.inl _ => 0
    | Sum.inr b => u a b
  (δA a) ^ (tm - t) * util

/-- **Payoff $V_t(b, m)$.** For $1 \le t \le T$, $V_t(b, m) = \delta_b^{t_m(b) - t} v(m_T(b), b)$,
where $v(m_T(b), b)$ is $v(a, b)$ when $m_T(b) = a$ is a side-$A$ agent, and $0$ otherwise. It is
defined for every side-$B$ agent.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §2, p. 692. -/
def payoffV {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (δB : B → ℝ) (v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (b : B) : ℝ :=
  let tm := matchTimeB E m t b
  let last : Fin T := ⟨T - 1, by omega⟩
  let util : ℝ :=
    match m.toFun last (Sum.inr b) with
    | Sum.inr _ => 0
    | Sum.inl a => v a b
  (δB b) ^ (tm - t) * util

/-- **Stability for $T = 1$.** For an economy $E^1 = (A_1, B_1)$, the matching $m$ is stable if
$U_1(a, m) \ge 0$ for every $a \in A_1$, $V_1(b, m) \ge 0$ for every $b \in B_1$, and no pair
$(a, b) \in A_1 \times B_1$ has $u(a, b) > U_1(a, m)$ and $v(a, b) > V_1(b, m)$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 4,
p. 692. -/
def IsOnePeriodStable {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : DynEcon A B 1) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) : Prop :=
  (∀ a ∈ E.cumA 1, 0 ≤ payoffU E m δA u 1 (by omega) (by omega) a) ∧
  (∀ b ∈ E.cumB 1, 0 ≤ payoffV E m δB v 1 (by omega) (by omega) b) ∧
  ¬ ∃ a ∈ E.Aarr ⟨0, by omega⟩, ∃ b ∈ E.Barr ⟨0, by omega⟩,
    u a b > payoffU E m δA u 1 (by omega) (by omega) a ∧
    v a b > payoffV E m δB v 1 (by omega) (by omega) b

/-- **Side-$A$ agents who match in period $t$.** For $1 \le t \le T$, the set
$A^m_t = \{a \in A(m^{t-1}) : m_t(a) \ne a\}$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 5,
p. 696. -/
def matchedA {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset A :=
  (availA E m t ht1 htT).filter
    (fun a => m.toFun ⟨t - 1, by omega⟩ (Sum.inl a) ≠ Sum.inl a)

/-- **Side-$B$ agents who match in period $t$.** For $1 \le t \le T$, the set
$B^m_t = \{b \in B(m^{t-1}) : m_t(b) \ne b\}$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 5,
p. 696. -/
def matchedB {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Finset B :=
  (availB E m t ht1 htT).filter
    (fun b => m.toFun ⟨t - 1, by omega⟩ (Sum.inr b) ≠ Sum.inr b)

/-- **Stable among those who match in period $t$.** For $1 \le t \le T$: $U_t(a, m) \ge 0$ for every
$a \in A^m_t$, $V_t(b, m) \ge 0$ for every $b \in B^m_t$, and no pair
$(a, b) \in A^m_t \times B^m_t$ has $u(a, b) > U_t(a, m)$ and $v(a, b) > V_t(b, m)$. The source asks
that $m_t$ be stable in the one-period economy $(A^m_t, B^m_t)$; here the conditions are written
with the payoffs $U_t$ and $V_t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 5,
p. 696. -/
def IsStableAmongMatched {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  (∀ a ∈ matchedA E m t ht1 htT, 0 ≤ payoffU E m δA u t ht1 htT a) ∧
  (∀ b ∈ matchedB E m t ht1 htT, 0 ≤ payoffV E m δB v t ht1 htT b) ∧
  ¬ ∃ a ∈ matchedA E m t ht1 htT, ∃ b ∈ matchedB E m t ht1 htT,
    u a b > payoffU E m δA u t ht1 htT a ∧
    v a b > payoffV E m δB v t ht1 htT b

/-- **Family of correspondences $D$.** An assignment of a set $D_T(E^T)$ of matchings to every
length $T$ and every economy $E^T$ of length $T$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), §3, p. 696 (the
correspondences $D_t$). -/
abbrev DynFamily (A B : Type*) [DecidableEq A] [DecidableEq B] :=
  ∀ (T : ℕ) (E : DynEcon A B T), Set (DynMatching E)

/-- **Conjecture for agent $k$.** For $1 \le t \le T$, the matching $\tilde m$ is a conjecture for
$k$ at $m$ in period $t$ if $\tilde m_s = m_s$ for every period $s < t$; $\tilde m_t(k) = k$; either
$t = T$, or some $m' \in D_{T-t}(E^T_{t+1}(\tilde m^t))$ has $\tilde m_{t+j}(k') = m'_j(k')$ for
every $1 \le j \le T - t$ and every agent $k'$ that is not in $\mathbf A_t \cup \mathbf B_t$ or has
$\tilde m_t(k') = k'$; and $\tilde m_t$ is stable among those who match in period $t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), equation (1) and
footnote 3, p. 696. -/
def IsConjecture {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : A ⊕ B) (mTil : DynMatching E) :
    Prop :=
  (∀ i : Fin T, i.val + 1 < t → mTil.toFun i = m.toFun i) ∧
  (mTil.toFun ⟨t - 1, by omega⟩ k = k) ∧
  (t = T ∨ ∃ mCont : DynMatching (contEcon E mTil t ht1 htT),
    mCont ∈ D (T - t) (contEcon E mTil t ht1 htT) ∧
    ∀ (j : Fin (T - t)) (k2 : A ⊕ B),
      (k2 ∉ E.arrived t ∨ mTil.toFun ⟨t - 1, by omega⟩ k2 = k2) →
      mTil.toFun ⟨t + j.val, by omega⟩ k2 = mCont.toFun j k2) ∧
  IsStableAmongMatched E mTil δA δB u v t ht1 htT

/-- **The set $M^D(k, m^{t-1})$.** For $1 \le t \le T$, the set of conjectures $\tilde m$ for $k$ at
$m$ in period $t$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), equation (1),
p. 696. -/
def Conjectures {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : A ⊕ B) : Set (DynMatching E) :=
  { mTil | IsConjecture D E m δA δB u v t ht1 htT k mTil }

/-- **Condition (D1).** For $1 \le t \le T$, every $a \in A(m^{t-1})$ has some
$\tilde m \in M^D(a, m^{t-1})$ with $U_t(a, m) \ge U_t(a, \tilde m)$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 6,
p. 697. -/
def DynCondD1 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ∀ a ∈ availA E m t ht1 htT,
    ∃ mTil ∈ Conjectures D E m δA δB u v t ht1 htT (Sum.inl a),
      payoffU E m δA u t ht1 htT a ≥ payoffU E mTil δA u t ht1 htT a

/-- **Condition (D2).** For $1 \le t \le T$, every $b \in B(m^{t-1})$ has some
$\tilde m \in M^D(b, m^{t-1})$ with $V_t(b, m) \ge V_t(b, \tilde m)$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 6,
p. 697. -/
def DynCondD2 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (D : DynFamily A B) (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ∀ b ∈ availB E m t ht1 htT,
    ∃ mTil ∈ Conjectures D E m δA δB u v t ht1 htT (Sum.inr b),
      payoffV E m δB v t ht1 htT b ≥ payoffV E mTil δB v t ht1 htT b

/-- **Condition (D3).** For $1 \le t \le T$, no pair $(a, b) \in A(m^{t-1}) \times B(m^{t-1})$ has
$u(a, b) > U_t(a, m)$ and $v(a, b) > V_t(b, m)$. The source writes the set of pairs as
$A(m^{t-1}) \cup B(m^{t-1})$; here the pairs range over $A(m^{t-1}) \times B(m^{t-1})$.

Source: L. Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), Definition 6,
p. 697. -/
def DynCondD3 {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ}
    (E : DynEcon A B T) (m : DynMatching E)
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : Prop :=
  ¬ ∃ a ∈ availA E m t ht1 htT, ∃ b ∈ availB E m t ht1 htT,
    u a b > payoffU E m δA u t ht1 htT a ∧
    v a b > payoffV E m δB v t ht1 htT b

end MathlibExt.GameTheory.DynamicStabilityWanted

end

public section

namespace MathlibExt.GameTheory.Matching.DynamicStability

open MathlibExt.GameTheory.DynamicStabilityWanted

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

-- The family by recursion on the length: every matching at length `0`, the stable ones at length
-- `1`, and from length `2` on those that satisfy (D1)–(D3) with the sets at shorter lengths.
private def family (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) : DynFamily A B
  | 0, _ => Set.univ
  | 1, E => {m | IsOnePeriodStable E m δA δB u v}
  | T + 2, E => {m | ∀ (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T + 2),
      DynCondD1 (fun T' E' => if _ : T' < T + 2 then family δA δB u v T' E' else ∅)
        E m δA δB u v t ht1 htT ∧
      DynCondD2 (fun T' E' => if _ : T' < T + 2 then family δA δB u v T' E' else ∅)
        E m δA δB u v t ht1 htT ∧
      DynCondD3 E m δA δB u v t ht1 htT}
termination_by T _ => T

private theorem family_one (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) (E : DynEcon A B 1) :
    family δA δB u v 1 E = {m | IsOnePeriodStable E m δA δB u v} := by
  rw [family]

private theorem family_add_two (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) (T : ℕ)
    (E : DynEcon A B (T + 2)) :
    family δA δB u v (T + 2) E = {m | ∀ (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T + 2),
      DynCondD1 (fun T' E' => if _ : T' < T + 2 then family δA δB u v T' E' else ∅)
        E m δA δB u v t ht1 htT ∧
      DynCondD2 (fun T' E' => if _ : T' < T + 2 then family δA δB u v T' E' else ∅)
        E m δA δB u v t ht1 htT ∧
      DynCondD3 E m δA δB u v t ht1 htT} := by
  rw [family]

-- (D1) and (D2) in period `t` look at the family only at length `T - t`.
private theorem dynCondD1_congr {T : ℕ} {D₁ D₂ : DynFamily A B} {E : DynEcon A B T}
    {m : DynMatching E} {δA : A → ℝ} {δB : B → ℝ} {u v : A → B → ℝ} {t : ℕ} {ht1 : 1 ≤ t}
    {htT : t ≤ T} (h : D₁ (T - t) = D₂ (T - t)) :
    DynCondD1 D₁ E m δA δB u v t ht1 htT ↔ DynCondD1 D₂ E m δA δB u v t ht1 htT := by
  unfold DynCondD1 Conjectures IsConjecture
  rw [h]

private theorem dynCondD2_congr {T : ℕ} {D₁ D₂ : DynFamily A B} {E : DynEcon A B T}
    {m : DynMatching E} {δA : A → ℝ} {δB : B → ℝ} {u v : A → B → ℝ} {t : ℕ} {ht1 : 1 ≤ t}
    {htT : t ≤ T} (h : D₁ (T - t) = D₂ (T - t)) :
    DynCondD2 D₁ E m δA δB u v t ht1 htT ↔ DynCondD2 D₂ E m δA δB u v t ht1 htT := by
  unfold DynCondD2 Conjectures IsConjecture
  rw [h]

/-- **Dynamically stable matchings for any discount factors.**
Let $A$ and $B$ be the agents of the two sides of a market, each side a type with decidable
equality. Each $a \in A$ has a discount factor $\delta_a \in \mathbb R$ and a utility
$u(a, b) \in \mathbb R$ for each $b \in B$, each $b \in B$ has a discount factor
$\delta_b \in \mathbb R$ and a utility $v(a, b) \in \mathbb R$ for each $a \in A$, and an agent
who ends single gets $0$. An economy $E^T$ of length $T$ lists, for each
period $t = 1, \dots, T$, finite sets $A_t \subseteq A$ and $B_t \subseteq B$ of arriving agents;
$\mathbf A_t$ and $\mathbf B_t$ are the agents of each side who have arrived by period $t$.

* A period-$t$ matching is a map $f$ on the agents of both sides that sends each $a$ in
  $\mathbf A_t$ to itself or to some $b$ in $\mathbf B_t$ and each $b$ in $\mathbf B_t$ to itself
  or to some $a$ in $\mathbf A_t$, with $f(f(k)) = k$ for every agent $k$ who has arrived by
  period $t$ and $f(k) = k$ for every other agent. A matching $m = (m_1, \dots, m_T)$ of $E^T$ has a
  period-$t$ matching $m_t$ for each $t$ and is irreversible: if $s \le r$ and $m_s(k) \ne k$,
  then $m_r(k) = m_s(k)$.
* The agents who can match in period $t$ are those of $A_t$ and $B_t$ and, for $t \ge 2$, those
  who have arrived by period $t - 1$ and whom $m_{t-1}$ leaves single. For such an agent $a$, let
  $t_m(a)$ be the first period $s \ge t$ with $m_s(a) \ne a$, or $T$ if there is none; then
  $a$'s payoff is $U_t(a, m) = \delta_a^{t_m(a) - t} u(a, m_T(a))$, where $u(a, m_T(a)) = 0$ when
  $m_T(a) = a$. The payoff $V_t(b, m)$ of an agent $b$ of side $B$ is defined in the same way.
* After period $t$, the continuation economy of $m$ has length $T - t$. When $t = T$ it has no
  arrivals; otherwise its first arrivals are the agents who can match in period $t + 1$, and its
  later ones those of periods $t + 2, \dots, T$.
* The period-$t$ matching $m_t$ is stable among those who match in period $t$ when every agent
  who can match in period $t$ and whom $m_t$ matches has a nonnegative payoff $U_t$ or $V_t$, and
  no two such agents $a$ and $b$ have $u(a, b) > U_t(a, m)$ and $v(a, b) > V_t(b, m)$.

For a family $D$ that assigns to each length $T$ and each economy $E^T$ of that length a set
$D_T(E^T)$ of its matchings, a conjecture for an agent $k$ at $m$ in period $t$ is a matching
$\tilde m$ of $E^T$ that agrees with $m$ before period $t$ and leaves $k$ single in period $t$,
whose period-$t$ matching is stable among those who match in period $t$, and, when $t < T$, whose
periods $t + 1, \dots, T$, for every agent who has not arrived by period $t$ or is single in
period $t$, agree with those of some element of $D_{T - t}$ of the continuation economy of
$\tilde m$.

The construction gives a family $D$ such that, for every economy:

* $D_1(E^1)$ is the set of stable matchings of $E^1$: those $m$ such that $U_1(a, m) \ge 0$ for
  every $a \in A_1$, $V_1(b, m) \ge 0$ for every $b \in B_1$, and no $a \in A_1$ and $b \in B_1$
  have $u(a, b) > U_1(a, m)$ and $v(a, b) > V_1(b, m)$;
* for $T \ge 2$, a matching $m$ of $E^T$ is in $D_T(E^T)$ exactly when, in every period $t$, every
  agent $a$ of side $A$ who can match in period $t$ has a conjecture $\tilde m$ for $a$ at $m$ in
  period $t$, formed with $D$ itself, such that $U_t(a, m) \ge U_t(a, \tilde m)$, every agent $b$
  of side $B$ who can match has one such that $V_t(b, m) \ge V_t(b, \tilde m)$, and no two
  agents $a$ and $b$ who can match in period $t$ have $u(a, b) > U_t(a, m)$ and
  $v(a, b) > V_t(b, m)$.

It is built by recursion on the length; every matching of an economy of length $0$ is in $D_0$.

Source: [L. Doval, *Dynamically stable matching* (§2, pp. 691–692, with Definition 4, and §3,
equation (1) with footnote 3, and Definitions 5 and 6, pp. 696–697)][doval2022dynamically], stated
there for finitely many agents with discount factors in $[0, 1]$ and economies whose arrivals in
different periods are disjoint; any agents and discount factors, economies with overlapping
arrivals, period matchings defined on all agents, irreversibility on both sides, blocking pairs
drawn from the agents of each side who can match, stability among those who match stated with the
payoffs, and the family's value at length $0$ are derived here. -/
def dynamicStability (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) :
    { D : DynFamily A B //
      (∀ (E : DynEcon A B 1) (m : DynMatching E),
        m ∈ D 1 E ↔ IsOnePeriodStable E m δA δB u v) ∧
      (∀ (T : ℕ) (_hT : 2 ≤ T) (E : DynEcon A B T) (m : DynMatching E),
        m ∈ D T E ↔
          ∀ (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T),
            DynCondD1 D E m δA δB u v t ht1 htT ∧
            DynCondD2 D E m δA δB u v t ht1 htT ∧
            DynCondD3 E m δA δB u v t ht1 htT) } :=
  ⟨family δA δB u v, fun E m => by rw [family_one]; rfl, fun T hT E m => by
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 2 := ⟨T - 2, by omega⟩
    rw [family_add_two]
    refine forall_congr' fun t => forall_congr' fun ht1 => forall_congr' fun htT => ?_
    have h : (fun T' (E' : DynEcon A B T') =>
        if _ : T' < T + 2 then family δA δB u v T' E' else ∅) (T + 2 - t) =
          family δA δB u v (T + 2 - t) :=
      funext fun _ => dite_eq_left (by omega)
    exact and_congr (dynCondD1_congr h) (and_congr (dynCondD2_congr h) Iff.rfl)⟩

end MathlibExt.GameTheory.Matching.DynamicStability

end

@[expose] public section

namespace MathlibExt.GameTheory.DynamicStabilityWanted

-- The discount bounds and `Fintype` instances are unused: the general `dynamicStability` drops
-- them.
set_option linter.unusedVariables false in
/-- **Dynamic stability for matching markets.** Fix finite agent types on two sides with
discount factors in `[0, 1]` and utilities for matched partners (unmatched gives `0`).
An economy lists per-period arrivals `A_t`, `B_t`. A period-`t` matching is a map on the
agents arrived by `t` sending each `a` to itself or to an arrived `b` and each `b` to
itself or to an arrived `a`, involutive on arrived agents and the identity elsewhere; a
matching gives such a map for every period and is irreversible once matched. The
available agents at period `t` are the agents arrived by period `t - 1` who are single
under `m_{t-1}`, together with the new arrivals `A_t` (and likewise `B_t` on the other
side). For `a` available at period `t`, the payoff is
`U_t(a, m) = δ_a ^ (t_m(a) - t) * u(a, m_T(a))`, where `t_m(a)` is the first date
`s ≥ t` with `m_s(a) ≠ a`, or `T` if there is none, and `V_t(b, m)` is defined
symmetrically. The continuation economy after period `t` lists arrivals
`(A(m^t), A_{t+2}, …, A_T)` and `(B(m^t), B_{t+2}, …, B_T)`, where `A(m^t)` are the
agents available at `t + 1`. A period-`t` matching is stable among those who match at `t`
if the available agents that `m_t` matches are individually rational with no blocking
pair among them. The family `D` is characterized on pairwise-disjoint economies of
horizon at least `1` (entries at horizon `0` and on economies without pairwise disjoint
arrivals are unconstrained): at horizon `1`, `m ∈ D 1 E` iff `m` is stable (individually
rational with no blocking pair in `A₁ × B₁`); at horizon `T ≥ 2`, `m ∈ D T E` iff at
every period `t`, (D1) every available `a` has some conjecture `mTil ∈ M^D(a, m^{t-1})`
with `U_t(a, m) ≥ U_t(a, mTil)`, (D2) every available `b` has some conjecture
`mTil ∈ M^D(b, m^{t-1})` with `V_t(b, m) ≥ V_t(b, mTil)`, and (D3) no pair `(a, b)` in
`availA × availB` has `u a b > U_t(a, m)` and `v a b > V_t(b, m)`. A conjecture for `k`
agrees with `m` before period `t`, leaves `k` single at `t`, coincides after `t` for
agents unmatched by the end of `t` with some element of `D (T - t)` of the continuation
economy (vacuous when `t = T`), and is stable among those who match at `t`. In (D3) pairs
range over the product of the available sets on the two sides.

Source: Laura Doval, "Dynamically stable matching", Theoretical Economics 17 (2022),
687--724, Definitions 1--6 and equation (1) (Sections 2--3).
https://doi.org/10.3982/TE4187 -/
@[nolint unusedArguments]
def dynamicStability {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ)
    (hδA : ∀ a, 0 ≤ δA a ∧ δA a ≤ 1)
    (hδB : ∀ b, 0 ≤ δB b ∧ δB b ≤ 1) :
    { D : DynFamily A B //
      (∀ (E : DynEcon A B 1), IsPairwiseDisjoint E →
        ∀ m : DynMatching E, m ∈ D 1 E ↔ IsOnePeriodStable E m δA δB u v) ∧
      (∀ (T : ℕ) (_hT : 2 ≤ T) (E : DynEcon A B T),
        IsPairwiseDisjoint E →
        ∀ m : DynMatching E,
          m ∈ D T E ↔
            ∀ (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T),
              DynCondD1 D E m δA δB u v t ht1 htT ∧
              DynCondD2 D E m δA δB u v t ht1 htT ∧
              DynCondD3 E m δA δB u v t ht1 htT) } :=
  ⟨(MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v).1,
    fun E _ m =>
      (MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v).2.1 E m,
    fun T hT E _ m =>
      (MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v).2.2 T hT E m⟩

end MathlibExt.GameTheory.DynamicStabilityWanted

end
