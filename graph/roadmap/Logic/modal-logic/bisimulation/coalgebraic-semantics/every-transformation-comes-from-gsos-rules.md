# Over finitely many actions, every natural transformation of GSOS type comes from rules

Let $A$ be a finite set of actions, $\Sigma$ a signature with finite arities, $T$ its
[term monad](term-monad-of-a-signature.md) and $BX = (\mathcal{P}_{\mathrm{fin}} X)^A$. For every natural
transformation

$$
\rho \colon \Sigma(\mathrm{Id} \times B) \Rightarrow BT
$$

there is an image-finite set $R$ of [GSOS rules](gsos-rule.md) with $\rho = [\![R]\!]$, where $[\![R]\!]$ is
[the natural transformation of $R$](natural-transformation-of-a-gsos-rule-set.md).

The rules can be chosen complete: for each argument $x_i$, every action occurs either in its positive
premises or in its negative premises.

## Expansion

A good expansion separates the two steps of the proof: a bound, for each operator, on the number of
variables that occur in the terms of $\rho$ at elements with arbitrarily many successors, and the
comparison of $\rho$ with $[\![R]\!]$ through surjective renamings.

## Depends on

- [The natural transformation of an image-finite set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md)

## Proof depends on

- [Term monad of a signature](term-monad-of-a-signature.md), for the action of $T$ on renamings

## Remarks

The source's claims beyond the statement above. Turi and Plotkin state, in Theorem 1.1 and the sentence before it, a one-to-one correspondence between these natural transformations and the image finite sets of GSOS rules up to an equivalence of rule sets, for which they refer to the notion of provable rules of Fokkink and van Glabbeek, Definition 2.5 (not read; unverified). This page does not assert that correspondence.

## Sources

- The result is derived here. It is the surjectivity in the correspondence of D. Turi and G. Plotkin, "Towards
  a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), Theorem 1.1 (not read;
  unverified).
- For the notion of provable rules: W. Fokkink and R. van Glabbeek, "Ntyft/ntyxt rules reduce to ntree rules", *Information and Computation* 126(1), 1996,
  Definition 2.5 (not read; unverified).
