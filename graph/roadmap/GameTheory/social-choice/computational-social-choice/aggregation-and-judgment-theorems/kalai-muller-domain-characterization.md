# Kalai-Muller characterization of non-dictatorial domains

A common domain of strict preferences admits a non-dictatorial Arrovian social welfare function for some number of voters exactly when it admits one for two voters, which happens exactly when the domain is decomposable in the sense below.

**Setting.** Let $X$ be finite with $|X|\ge 3$ and let $D$ be a set of linear orders on $X$ in which every pair is *non-trivial*: for all $x\ne y$ some order in $D$ ranks $x$ above $y$ and some ranks $y$ above $x$. For $n\ge 2$, an *Arrovian social welfare function* on $D$ is a map $F:D^n\to\mathcal L(X)$ to linear orders satisfying IIA and weak Pareto; it is *dictatorial* if $F(\succ)={\succ_d}$ for a fixed voter $d$ and all profiles.

**Definition (decomposable domain).** For a set $\Omega$ of ordered pairs of distinct alternatives, the two-voter rule $F_\Omega$ ranks $x$ above $y$ iff both voters do, or voter 1 prefers $x$, voter 2 prefers $y$ and $(x,y)\in\Omega$, or voter 2 prefers $x$, voter 1 prefers $y$ and $(y,x)\notin\Omega$. The domain $D$ is *decomposable* if $F_\Omega(\succ_1,\succ_2)$ is transitive for all $\succ_1,\succ_2\in D$ for some $\Omega$ that is neither empty nor the set of all ordered pairs.

**Theorem (Kalai-Muller 1977).** The following are equivalent:

1. for some $n\ge 2$, $D$ admits a non-dictatorial Arrovian social welfare function on $D^n$;
2. $D$ admits a non-dictatorial Arrovian social welfare function on $D^2$;
3. $D$ is decomposable.

Kalai and Muller also show these conditions are equivalent to the existence of a non-dictatorial nonmanipulable voting procedure on $D$ in their sense.

## Expansion

- For two voters, IIA and Pareto reduce any Arrovian rule to the pair-splitting rule of some set Omega, so two-voter possibility is decomposability.
- A two-voter non-dictatorial rule extends to n voters by applying it to voters 1 and 2.
- Conversely, derive a decomposition from an n-voter non-dictatorial rule by a separate argument on its decisive groups for single ordered pairs. Merging the voters into two blocks is not enough: majority rule for an odd number of voters on a single-peaked domain of three alternatives is non-dictatorial, but every merge into two blocks gives a dictatorial two-voter rule.
- Relate the resulting binary decompositions to nonmanipulable voting procedures as in the source.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kalai and Muller (1977), Characterization of domains admitting nondictatorial social welfare functions and nonmanipulable voting procedures, Journal of Economic Theory 16, 457-469](https://doi.org/10.1016/0022-0531(77)90019-9)
