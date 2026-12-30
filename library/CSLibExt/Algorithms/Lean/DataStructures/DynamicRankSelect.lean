/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card

/-!
# Dynamic rank/select dictionaries

For $U\in\mathbb{N}$, a dynamic rank/select dictionary (a dynamic fully indexable dictionary)
keeps a subset $S$ of the universe $[U]=\{0,\dots,U-1\}$ under four operations: it inserts a
key $x\notin S$, deletes a key $x\in S$, answers $\mathrm{rank}(x)$, the number of keys of $S$
below $x$, and answers $\mathrm{select}(i)$, the $i$-th smallest key of $S$ when there is one.
This module states that contract for a data structure given by its type of states, the set of
keys each state stores, and the four operations. It models neither space nor time.

## Main definitions

* `Cslib.Algorithms.Lean.DynamicRankSelect.IsDynamicRankSelectDictionary`: the operations of a
  data structure meet the contract of a dynamic rank/select dictionary.

## References

* [W. Kuszmaul, J. Liang and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the
  Tree-Structure Bottleneck* (§1, p. 1; §2, Preliminaries, p. 3)][kuszmaulLiangZhou2025succinctv1]
-/

public section

namespace Cslib.Algorithms.Lean.DynamicRankSelect

/-- **Dynamic rank/select dictionary.** Let $U\in\mathbb{N}$ and $[U]=\{0,\dots,U-1\}$, the set of
keys (in Lean, the type `Fin U`). Consider a data structure with a type $\Sigma$ of states, in
which each state $s\in\Sigma$ stores a set $S(s)\subseteq[U]$ of keys, and with four operations:
for a state $s$, $\mathrm{insert}(s,x)$ and $\mathrm{delete}(s,x)$ are new states for
$x\in[U]$, $\mathrm{rank}(s,x)\in\mathbb{N}$ for $x\in[U]$, and $\mathrm{select}(s,i)$ is a key
or no key for $i\in\mathbb{N}$. The structure is a dynamic rank/select dictionary (a dynamic
fully indexable dictionary) when, for every state $s$ with $S=S(s)$:

1. for $x\in[U]\setminus S$, the state $\mathrm{insert}(s,x)$ stores $S\cup\{x\}$;
2. for $x\in S$, the state $\mathrm{delete}(s,x)$ stores $S\setminus\{x\}$;
3. for $x\in[U]$, $\mathrm{rank}(s,x)=|\{y\in S:y < x\}|$;
4. for $i\in\mathbb{N}$, $\mathrm{select}(s,i)$ is the $i$-th smallest key of $S$, the key
   $y\in S$ with $|\{z\in S:z < y\}|+1=i$, and is no key when there is no such $y$, that is,
   when $i=0$ or $i>|S|$.

Keys are counted from $1$, so $\mathrm{select}(s,1)$ is the least key of $S$; the `select`
functions of main's binary search trees count from $0$ instead. The contract fixes no initial
state, and it models neither space nor time. An empty type of states meets it vacuously.

Source: [W. Kuszmaul, J. Liang and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the
Tree-Structure Bottleneck* (§1, p. 1; §2, Preliminaries, p. 3)][kuszmaulLiangZhou2025succinctv1],
which defines the four operations on a set of keys from $[U]$. -/
def IsDynamicRankSelectDictionary {U : ℕ} {σ : Type*} (keys : σ → Finset (Fin U))
    (insertKey deleteKey : σ → Fin U → σ) (rank : σ → Fin U → ℕ)
    (select : σ → ℕ → Option (Fin U)) : Prop :=
  (∀ s x, x ∉ keys s → keys (insertKey s x) = insert x (keys s)) ∧
    (∀ s x, x ∈ keys s → keys (deleteKey s x) = (keys s).erase x) ∧
    (∀ s x, rank s x = ((keys s).filter (· < x)).card) ∧
    (∀ s i y, select s i = some y ↔ y ∈ keys s ∧ ((keys s).filter (· < y)).card + 1 = i)

/-- **Unfolding the dynamic rank/select contract.** Let $U\in\mathbb{N}$ and
$[U]=\{0,\dots,U-1\}$. A data structure whose states $s$ store sets $S(s)\subseteq[U]$, with
operations $\mathrm{insert}$, $\mathrm{delete}$, $\mathrm{rank}$ and $\mathrm{select}$, is a
dynamic rank/select dictionary exactly when, for every state $s$: $\mathrm{insert}(s,x)$ stores
$S(s)\cup\{x\}$ for $x\notin S(s)$; $\mathrm{delete}(s,x)$ stores $S(s)\setminus\{x\}$ for
$x\in S(s)$; $\mathrm{rank}(s,x)=|\{y\in S(s):y < x\}|$ for every $x$; and, for all $i\in\mathbb{N}$
and $y\in[U]$, $\mathrm{select}(s,i)=y$ exactly when $y\in S(s)$ and
$|\{z\in S(s):z < y\}|+1=i$. An empty type of states meets these conditions vacuously.

Source: derived here. -/
theorem isDynamicRankSelectDictionary_iff {U : ℕ} {σ : Type*} (keys : σ → Finset (Fin U))
    (insertKey deleteKey : σ → Fin U → σ) (rank : σ → Fin U → ℕ)
    (select : σ → ℕ → Option (Fin U)) :
    IsDynamicRankSelectDictionary keys insertKey deleteKey rank select ↔
      (∀ s x, x ∉ keys s → keys (insertKey s x) = insert x (keys s)) ∧
        (∀ s x, x ∈ keys s → keys (deleteKey s x) = (keys s).erase x) ∧
        (∀ s x, rank s x = ((keys s).filter (· < x)).card) ∧
        (∀ s i y, select s i = some y ↔ y ∈ keys s ∧ ((keys s).filter (· < y)).card + 1 = i) :=
  Iff.rfl

end Cslib.Algorithms.Lean.DynamicRankSelect
