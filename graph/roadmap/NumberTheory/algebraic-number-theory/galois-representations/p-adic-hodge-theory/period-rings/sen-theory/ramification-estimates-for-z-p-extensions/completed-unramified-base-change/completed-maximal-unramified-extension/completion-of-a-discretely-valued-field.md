# The completion of a discretely valued field

Let $K$ be a field with a discrete valuation $v$, valuation ring $A$, maximal ideal $\mathfrak{m}$ and uniformizer $\pi$, and let $\hat K$ be the completion of $K$ for $v$, with $\hat A = \{a \in \hat K : v(a) \ge 0\}$ and $\hat{\mathfrak{m}} = \{a \in \hat K : v(a) > 0\}$ for the extended valuation. Then $\hat K$ is complete and discretely valued, with the same value group as $K$, $\pi$ generates $\hat{\mathfrak{m}}$, and for every $n \ge 1$ the map $A/\mathfrak{m}^n \to \hat A/\hat{\mathfrak{m}}^n$ is an isomorphism. In particular $\hat K$ has the same residue field $A/\mathfrak{m}$ as $K$.

## Depends on

None among the pages.

## Proof depends on

None among the pages.

The values $v(a_n)$ of a sequence in $K$ converging to $a \ne 0$ in $\hat K$ are eventually equal to $v(a)$, as the value group is discrete; so $v(\hat K^\times) = v(K^\times)$, and $\pi$, of valuation $1$, generates $\hat{\mathfrak{m}}$. The ring $\hat A$ is the closure of $A$, and $\hat{\mathfrak{m}}^n$ that of $\mathfrak{m}^n$. As $\mathfrak{m}^n$ is closed in $A$, the map $A/\mathfrak{m}^n \to \hat A/\hat{\mathfrak{m}}^n$ is injective, and as $\hat{\mathfrak{m}}^n$ is open, it is surjective (Milne, Lemma 7.25).

## Sources

- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  "Completions in the nonarchimedean case", p. 116 ($|\hat K^\times| = |K^\times|$, so the absolute value of $\hat K$ is discrete, and the normalized valuation extends to $\hat K$; $\hat A$ and $\hat{\mathfrak{m}}$ are the closures of $A$ and $\mathfrak{m}$, and $\pi$ generates $\hat{\mathfrak{m}}$), and Lemma 7.25 with its proof, p. 116 ($A/\mathfrak{m}^n \to \hat A/\hat{\mathfrak{m}}^n$ is an isomorphism).
