# Raw syntax and capture-avoiding substitution for intensional type theory

The object language of the $(\mathcal{U}, \Pi, \Sigma, =)$ fragment of the HoTT book's second presentation consists of raw expressions with binding, raw contexts, capture-avoiding substitution, and three syntactic forms of judgment. Expressions, contexts, and judgments belong to this formal object language rather than to a host language.

**Variables and raw expressions.** Fix a stock of variable names $x, y, z, \dots$ with an unlimited supply of distinct variables so that fresh variables can always be chosen for context extension and capture-avoiding renaming (Appendix A, Preliminaries, pp. 428–429; A.2.1, p. 434). The raw expressions of the fragment are generated inductively from variables and the type- and term-forming operations of the selected fragment:

- variables $x$;
- type universes $\mathcal{U}_i$, indexed by external natural numbers $i \in \mathbb{N}$ rather than by an object-language natural-number type (§1.3, pp. 24–25; A.2.3, p. 436);
- dependent function forms: $\prod_{(x:A)} B$ (binding free occurrences of $x$ in $B$, not in $A$), $\lambda(x:A).\, b$ (binding free occurrences of $x$ in $b$, not in $A$), and application $f(a)$ (A.2.4, pp. 436–437);
- dependent pair forms: $\sum_{(x:A)} B$ (binding free occurrences of $x$ in $B$, not in $A$), pairs $(a, b)$, and the primitive eliminator $\mathsf{ind}_{\sum_{(x:A)} B}(z.\, C,\, x.y.\, g,\, p)$ (binding $x$ in $B$, $z$ in $C$, and $x$ and $y$ in $g$; A.2.5, p. 437);
- identity type forms: $a =_A b$, reflexivity $\mathsf{refl}_a$, and the primitive eliminator $\mathsf{ind}_{=_A}(x.y.p.\, C,\, z.\, c,\, a,\, b,\, p')$ (binding $x$, $y$, and $p$ in $C$, and $z$ in $c$; A.2.10, p. 439).

Notational conventions of the source: when $x$ is not free in $B$, the non-dependent function type is defined by $A \to B :\equiv \prod_{(x:A)} B$ (A.2.4, p. 437) and the cartesian product by $A \times B :\equiv \sum_{(x:A)} B$ (A.2.5, p. 437). The expression $\lambda(x:A).\, b$ may be abbreviated $\lambda x.\, b$ on the understanding that the omitted type $A$ is filled in before type-checking (A.2.4, p. 437). Every universe in the formal syntax carries an explicit natural-number level $i$; omitting levels under *typical ambiguity* is an informal convention resolved by elaboration prior to checking a derivation (§1.3, p. 24; A.2.11, p. 440). Coproducts, empty, unit, and natural-number types (A.2.6–A.2.9, pp. 438–439), other inductive types (A.2.9, p. 439), defined constants (A.2.11, p. 440), higher inductive types (A.3.2, p. 441), and the axioms of function extensionality and univalence (A.3.1, pp. 440–441) are outside this fragment.

**Binding and $\alpha$-conversion.** Binding a variable $x$ in an expression $B$ forms an abstraction in which $x$ is local to $B$. Consistently renaming a bound variable everywhere within its scope (*$\alpha$-conversion*) leaves an expression unchanged; formally, an expression is an $\alpha$-equivalence class of syntactic forms differing only in the names of bound variables (§1.2, p. 23 and fn. 5; Appendix A, Preliminaries, p. 429).

**Capture-avoiding substitution.** For expressions $B$ and $a$ and a variable $x$, the single substitution $B[a/x]$ replaces every free occurrence of $x$ in $B$ by $a$, renaming bound variables as needed to prevent free variables of $a$ from being captured by binders in $B$ (§1.2, pp. 22–23; Appendix A, Preliminaries, p. 429). For an abstraction $x.\, B$, $(x.\, B)[a]$ denotes $B[a/x]$ (Preliminaries, p. 429). More generally, for distinct variables $x_1, \dots, x_n$ and expressions $a_1, \dots, a_n$, the simultaneous substitution $B[a_1, \dots, a_n / x_1, \dots, x_n]$ substitutes $a_1, \dots, a_n$ simultaneously for free occurrences of $x_1, \dots, x_n$ in $B$ while avoiding variable capture (Preliminaries, p. 429).

**Raw contexts and context substitution.** A context $\Gamma$ is a finite, possibly empty, ordered list $x_1:A_1, x_2:A_2, \dots, x_n:A_n$ of distinct variables $x_1, \dots, x_n$ paired with expressions $A_1, \dots, A_n$; the empty context is written $\cdot$, and contexts are juxtaposed as $\Gamma, \Delta$ with distinct variable names across the combined list (Preliminaries, p. 428; A.2.1, p. 434). For a trailing context $\Delta = (y_1:D_1, \dots, y_m:D_m)$ in $\Gamma, x:A, \Delta$ (where $y_1, \dots, y_m$ are distinct from $x$ and from the variables of $\Gamma$) and an expression $a$ whose free variables lie among the variables of $\Gamma$ (so none of $y_1, \dots, y_m$ occurs free in $a$, as holds whenever $\Gamma \vdash a : A$ in a well-formed context; Preliminaries, p. 428), single substitution $\Delta[a/x]$ acts componentwise on the types of $\Delta$, yielding $y_1:D_1[a/x], \dots, y_m:D_m[a/x]$ (used in A.2.2, p. 435).

**Syntactic judgment forms.** The deductive system acts on three forms of judgment: context well-formedness $\Gamma\;\mathsf{ctx}$, typing $\Gamma \vdash a : A$, and judgmental equality $\Gamma \vdash a \equiv a' : A$ (Preliminaries, p. 428; A.2, p. 433). When the context is empty, $\cdot \vdash a : A$ is also written $\vdash a : A$ (Preliminaries, p. 428). In a judgment $x_1:A_1, \dots, x_n:A_n \vdash a : A$, each variable $x_k$ has scope $A_{k+1}, \dots, A_n, a, A$ (Preliminaries, p. 429).

## Depends on

None.

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://hott.github.io/book/hott-online-82-g578b85c.pdf), first edition (online version `first-edition-82-g578b85c`), Institute for Advanced Study, Princeton, 2013: §1.2 (pp. 22–23, fn. 5: binding structure, capture avoidance, and $\alpha$-conversion), §1.3 (pp. 24–25: universe hierarchy with external natural-number levels and typical ambiguity), Appendix A, Preliminaries (pp. 428–429: contexts, the three judgment forms, capture-avoiding single and simultaneous substitution, abstraction, $\alpha$-equivalence classes, and scope), A.2 (p. 433), A.2.1 (p. 434: contexts and juxtaposition), A.2.2 (p. 435: context substitution $\Delta[a/x]$), A.2.3 (p. 436: universes), A.2.4 (pp. 436–437: $\Pi$-syntax, $A \to B$, and $\lambda x.\, b$), A.2.5 (p. 437: $\Sigma$-syntax, primitive eliminator binders, and $A \times B$), A.2.6–A.2.9 (pp. 438–439: excluded type formers and remark on other inductive types), A.2.10 (p. 439: identity-type syntax and eliminator binders), A.2.11 (p. 440: elaboration), and A.3 (pp. 440–441: excluded axioms and higher inductive types).
