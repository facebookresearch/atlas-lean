# Moving markers: cofinite exactly when ∃n ∃∞m P(n,m,x)

Given a computable condition $P(n,m,x)$, a uniform sequence of computably enumerable sets $B_x$ is built by moving markers along the complement of $B_x$, so that $B_x$ is cofinite if and only if $\exists n\,\exists^\infty m\,P(n,m,x)$ and coinfinite otherwise.

**Construction.** Let $P$ be a computable predicate on $\mathbb N^3$ and fix $x\in\mathbb N$. Define finite sets $B_{x,0}\subseteq B_{x,1}\subseteq\cdots$ by recursion on the stage $s$. Put $B_{x,0}=\emptyset$. Given the finite set $B_{x,s}$, let

$$
p_{0,s}<p_{1,s}<p_{2,s}<\cdots
$$

be the increasing enumeration of the infinite set $\mathbb N\setminus B_{x,s}$; the $n$-th *marker* sits at $p_{n,s}$. If some $n<s$ satisfies $P(n,s,x)$, let $n_s$ be the least such $n$ and *bump* marker $n_s$ by putting $B_{x,s+1}=B_{x,s}\cup\{p_{n_s,s}\}$. Otherwise put $B_{x,s+1}=B_{x,s}$. Let $B_x=\bigcup_s B_{x,s}$.

**Lemma.**

1. There is a total computable function $f$ such that $W_{f(x)}=B_x$ for every $x$, where $W_e=\mathrm{dom}(\varphi_e)$ for the standard numbering $(\varphi_e)$ of the partial computable functions.
2. For every $x$, the set $\mathbb N\setminus B_x$ is finite if and only if $\exists n\,\exists^\infty m\ P(n,m,x)$, where $\exists^\infty m$ means "there are infinitely many $m$ such that".

(The construction and its two properties are the moving-marker argument in the proof of Proposition 40.3 of the notes.)

## Depends on

- [Codes with finite domain](../../computability-theory/finiteness-problem-for-programs/finite-code.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../computability-theory/decidable-and-recognizable-predicates/exists-computable-code.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): the proof of Proposition 40.3 (printed page 105), the moving-marker construction with the markers $p_{0,s}<p_{1,s}<\cdots$ listing the complement $\overline{B_{x,s}}$, the claims about cofinite and coinfinite $B_x$, and the use of the s-m-n theorem to obtain $f$ with $B_x=W_{f(x)}$.
