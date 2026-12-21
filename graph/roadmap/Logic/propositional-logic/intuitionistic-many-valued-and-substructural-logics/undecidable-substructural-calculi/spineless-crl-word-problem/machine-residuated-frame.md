# Residuated frame and acceptance quasiequations of an and-branching counter machine

Let $\mathtt{M} = (\mathtt{R}_k, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $k$-counter machine](and-branching-counter-machines.md).

**Acceptance quasiequations.** Let $\mathtt{P}_{\mathrm{com}} := \mathtt{P} \cup \{x y \leq y x : x, y \in \mathtt{R}_k \cup \mathtt{Q}\}$ be the finite set of inequalities over the $\{\vee, \cdot, 1\}$-term algebra $\mathbf{T}(\mathtt{R}_k \cup \mathtt{Q})$ consisting of the instructions of $\mathtt{M}$ together with commutativity on generators (where an inequality $s \leq t$ abbreviates the equation $s \vee t = t$). For each instantaneous description $u \in \mathtt{ID}(\mathtt{M})$, represented by a $\{\vee, \cdot, 1\}$-term over $\mathtt{R}_k \cup \mathtt{Q}$, the *acceptance quasiequation* $\mathrm{acc}_{\mathtt{M}}(u)$ is

$$
\mathop{\&} \mathtt{P}_{\mathrm{com}} \implies u \leq q_f,
$$

over the finite presentation $\langle \mathtt{Q} \cup \mathtt{R}_k, \mathtt{P}_{\mathrm{com}} \rangle$ (with inequalities written as equations $s \vee t = t$).

**Machine residuated frame.** The *residuated frame of $\mathtt{M}$* is the structure $\mathbf{W}_{\mathtt{M}} := (W_{\mathtt{M}}, W_{\mathtt{M}}, N_{\mathtt{M}}, \cdot, 1)$, where $(W_{\mathtt{M}}, \cdot, 1)$ is the free commutative monoid $(\mathtt{Q} \cup \mathtt{R}_k)^* \subseteq A_{\mathtt{M}}$ and the binary relation $N_{\mathtt{M}} \subseteq W_{\mathtt{M}} \times W_{\mathtt{M}}$ is defined by

$$
x \mathrel{N_{\mathtt{M}}} y \iff x \cdot y \in \mathrm{Acc}(\mathtt{M}) \qquad (x, y \in W_{\mathtt{M}}).
$$

With $z \mathbin{/\!/} y := y \cdot z$, $\mathbf{W}_{\mathtt{M}}$ is a [commutative residuated frame](commutative-residuated-frames.md) (Lemma 4.2). Its Galois algebra is denoted $\mathbf{W}_{\mathtt{M}}^+$. The canonical assignment $e : \mathtt{Q} \cup \mathtt{R}_k \to W_{\mathtt{M}}^+$ is given by $e(a) := \{a\}^{\triangleright\triangleleft}$, with homomorphic extension $\bar{e} : \mathbf{T}(\mathtt{Q} \cup \mathtt{R}_k) \to \mathbf{W}_{\mathtt{M}}^+$.

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)
- [Commutative residuated frames and Galois algebras](commutative-residuated-frames.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 2 and Section 4, Lemma 4.2 of arXiv:2005.00645v1.
