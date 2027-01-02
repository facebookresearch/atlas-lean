# Savage's subjective expected utility theorem

Preferences over simple acts satisfying Savage's six postulates are represented by expected utility for a unique, convex-ranged, finitely additive subjective probability and a utility that is unique up to positive affine transformation.

**Theorem (Savage).** Let $S$ be a nonempty set of states (all subsets are events), $X$ a set of outcomes, and $\mathcal{F}$ the set of simple acts $f:S\to X$ (finitely many values). For acts $f,h$ and an event $E$ write $f_Eh$ for the act equal to $f$ on $E$ and to $h$ on $S\setminus E$, identify outcomes with constant acts, and call $E$ null if $f_Eh\sim g_Eh$ for all $f,g,h$. Let $\succsim$ be a relation on $\mathcal{F}$ such that:

- P1: $\succsim$ is complete and transitive;
- P2: for all $f,g,h,h'$ and $E$, $f_Eh\succsim g_Eh$ if and only if $f_Eh'\succsim g_Eh'$;
- P3: for every non-null $E$, all $x,y\in X$ and every $h$, $x_Eh\succsim y_Eh$ if and only if $x\succsim y$;
- P4: for all events $A,B$ and outcomes $x\succ y$, $x'\succ y'$, $x_Ay\succsim x_By$ if and only if $x'_Ay'\succsim x'_By'$;
- P5: there are $x,y\in X$ with $x\succ y$;
- P6: if $f\succ g$ and $x\in X$, there is a finite partition $\{E_1,\dots,E_k\}$ of $S$ with $x_{E_i}f\succ g$ and $f\succ x_{E_i}g$ for every $i$.

Then there are a unique finitely additive probability $P$ on $2^S$ that is convex-ranged (for every $E$ and $\alpha\in[0,1]$ there is $F\subseteq E$ with $P(F)=\alpha P(E)$) and a function $u:X\to\mathbb{R}$, unique up to positive affine transformation, such that for all $f,g\in\mathcal{F}$

$$
f\succsim g\iff\sum_{x\in X}u(x)\,P(f^{-1}(x))\ \ge\ \sum_{x\in X}u(x)\,P(g^{-1}(x)) ,
$$

and an event is null if and only if it has probability zero. Conversely, every such pair $(P,u)$ with $u$ nonconstant defines a relation satisfying P1–P6.

On simple acts the utility need not be bounded: for a convex-ranged finitely additive probability on all subsets of $S$, ranking simple acts by expected monetary value satisfies P1–P6 with $u(x)=x$ on $X=\mathbb{R}$. Savage's seventh postulate, which extends the representation to all acts, forces $u$ to be bounded; that extension is not stated here.

## Expansion

Define acts, conditional preference, null events and the qualitative probability relation induced by bets on events. Prove that P1–P6 give a fine and tight qualitative probability, which is represented by a unique nonatomic finitely additive probability (the Savage–de Finetti step). Show that acts with lottery-like structure under $\mu$ satisfy the von Neumann–Morgenstern axioms, and obtain $u$ from the expected utility theorem, which represents all simple acts. Acts with infinitely many values, and P7, are outside this statement.

## Depends on

- [Existence of an expected-utility representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio.md)

## Proof depends on

- [Existence of an expected-utility representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio.md)

## Sources

- L. J. Savage, *The Foundations of Statistics*, Wiley (1954); 2nd revised edition, Dover (1972), Chapters 2–5.
- I. Gilboa, *Theory of Decision under Uncertainty*, Cambridge University Press (2009), Chapter 10, <https://doi.org/10.1017/CBO9780511840203>.
- P. C. Fishburn, *Utility Theory for Decision Making*, Wiley (1970), Chapter 14.
