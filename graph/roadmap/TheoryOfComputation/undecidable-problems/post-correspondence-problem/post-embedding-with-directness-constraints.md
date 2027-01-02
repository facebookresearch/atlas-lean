# Post embedding problems with directness and codirectness constraints

The *regular Post embedding problem* asks for a word of a regular language whose image under one morphism is a subword of
its image under a second morphism; its variants also require this embedding on chosen prefixes or suffixes of the word.

For words $s$ and $t$, write $s \sqsubseteq t$ if $s$ is a *subword* (scattered subword) of $t$: $s$ arises from $t$ by
erasing some of its letters, possibly none and possibly all, that is, $s = a_1 a_2 \cdots a_n$ with letters $a_i$ and
$t = t_0 a_1 t_1 a_2 \cdots a_n t_n$ for some words $t_0, \dots, t_n$.

Let $\Sigma$ and $\Gamma$ be finite alphabets and $u, v : \Sigma^* \to \Gamma^*$ morphisms of free monoids. For a word
$\sigma \in \Sigma^*$ and a factorization $\sigma = \tau \tau'$, the word $\tau$ is a *prefix* and $\tau'$ a *suffix* of
$\sigma$; both may be empty.

- The *regular Post embedding problem* $\mathrm{PEP}$ asks, given $u$, $v$ and a regular language $R \subseteq \Sigma^*$,
  whether some $\sigma \in R$ satisfies $u(\sigma) \sqsubseteq v(\sigma)$.
- *Partial codirectness* adds a language $R' \subseteq \Sigma^*$ and asks whether some $\sigma \in R$ satisfies
  $u(\sigma) \sqsubseteq v(\sigma)$ and $u(\tau) \sqsubseteq v(\tau)$ for every suffix $\tau$ of $\sigma$ that belongs to
  $R'$. For regular $R'$ this problem is $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{codir}}$. In
  $\mathrm{PEP}^{\mathrm{partial[DCFL]}}_{\mathrm{codir}}$ the language $R'$ may be any
  [deterministic context-free language](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic-context-free.md),
  and in $\mathrm{PEP}^{\mathrm{partial[Pres]}}_{\mathrm{codir}}$ any Presburger-definable language, that is, the set of
  all words over $\Sigma$ whose
  [Parikh vector](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
  lies in a given
  [semilinear](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md),
  equivalently Presburger-definable, subset of $\mathbb{N}^{\Sigma}$. In all three problems $R$ is regular.
- *Partial directness*, $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{dir}}$, is the same as
  $\mathrm{PEP}^{\mathrm{partial}}_{\mathrm{codir}}$ with prefixes in place of suffixes. With $R' = \Sigma^*$ it requires
  $u(\tau) \sqsubseteq v(\tau)$ for every prefix $\tau$ of $\sigma$, the problem $\mathrm{PEP}_{\mathrm{dir}}$; with
  $R' = \emptyset$ it is $\mathrm{PEP}$.
- *Combined directness and codirectness*, $\mathrm{PEP}_{\mathrm{co\&dir}}$, asks, given $u$, $v$ and a regular language
  $R \subseteq \Sigma^*$, whether some $\sigma \in R$ satisfies $u(\tau) \sqsubseteq v(\tau)$ and
  $u(\tau') \sqsubseteq v(\tau')$ for every factorization $\sigma = \tau \tau'$.

A word $\sigma$ that meets the conditions of an instance is a *solution* of it. Instances are finite data: the morphisms are
given by the images of the letters, $R$ and a regular $R'$ by finite automata, a deterministic context-free $R'$ by a
[deterministic pushdown automaton](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md),
and a Presburger-definable $R'$ by the base and period vectors of finitely many linear sets whose union is its set of
Parikh vectors (equivalently, by a Presburger formula); the source does not spell out these encodings.

## Depends on

- [Regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Deterministic pushdown automaton](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
- [Deterministic context-free language](../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic-context-free.md)
- [Parikh image of a language](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, "Generalized Post embedding problems", *Theory of Computing Systems* 56(4):697–716, 2015, doi:[10.1007/s00224-014-9561-9](https://doi.org/10.1007/s00224-014-9561-9) (not read; unverified); read in arXiv:1109.1691v4: Section 1 ($\mathrm{PEP}$ and $\mathrm{PEP}_{\mathrm{dir}}$, p. 1), Section 2 (subwords, p. 3), Definition 4 (partial directness and codirectness, p. 4), and Section 7 (the deterministic context-free and Presburger-definable constraints and $\mathrm{PEP}_{\mathrm{co\&dir}}$, pp. 10–11).
