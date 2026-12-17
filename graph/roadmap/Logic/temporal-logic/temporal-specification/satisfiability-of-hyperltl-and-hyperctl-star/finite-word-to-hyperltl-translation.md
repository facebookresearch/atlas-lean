# The translation from finite-word first-order logic to HyperLTL preserves truth

Let $AP$ be a finite set of propositions and let $o\notin AP$. A word $w$ of length $k\ge 0$ over $2^{AP}$ is a first-order structure with domain $\{i\in\mathbb N:i<k\}$, numerical order $\le$, and a unary predicate $a$ for each $a\in AP$, true at $i$ exactly when $a\in w(i)$. Here $\mathbb N$ starts at zero. Given a strictly increasing function $f:\mathbb N\to\mathbb N$ with $f(0)>0$, let $E_f(w)=\{t_i:0\le i<k\}$, where the trace $t_i$ has label $w(i)$ at time zero, label $\{o\}$ at time $f(i)$, and the empty label at every other time. Let $\theta$ be an equality-free prenex first-order sentence whose only allowed atoms are $a(x)$ for $a\in AP$ and $x\le y$, with $x$ and $y$ position variables. Obtain the HyperLTL sentence $\widehat\theta$ by keeping the Boolean connectives and quantifier prefix, reading position variables as trace variables, and replacing $a(x)$ with $a_x$ and $x\le y$ with $\mathrm F(o_x\land\mathrm F o_y)$, where $\mathrm F$ includes the current time. Then $w\models\theta$ if and only if $E_f(w)\models\widehat\theta$, for every such $w$ and $f$.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Section 4.1, First-Order Logic over Words, Encodings of Words, and Lemma 4.4, pp. 3:10–3:12.
