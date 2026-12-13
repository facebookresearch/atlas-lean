# Lindström's theorem: characterization of first-order logic by compactness and Löwenheim–Skolem

First-order logic is the strongest abstract regular logic that simultaneously satisfies both the Compactness Theorem and the Downward Löwenheim–Skolem Theorem.

**Theorem (Lindström, 1969; Ebbinghaus, Flum, and Thomas, 1994, Chapter XIII).** Let $(\mathcal{L}, \models_{\mathcal{L}})$ be a *regular logical system* in the sense of Ebbinghaus, Flum, and Thomas (Chapter XIII, §1)—that is, a map assigning to each vocabulary $\tau$ a class of $\tau$-sentences with a satisfaction relation $\models_{\mathcal{L}}$ satisfying:

1. (**Monotonicity / reducts**) If $\tau \subseteq \tau'$, then $\mathcal{L}[\tau] \subseteq \mathcal{L}[\tau']$, and for every $\tau'$-structure $\mathfrak{A}$ and $\varphi \in \mathcal{L}[\tau]$, $\mathfrak{A} \models_{\mathcal{L}} \varphi \iff \mathfrak{A}|_\tau \models_{\mathcal{L}} \varphi$.
2. (**Isomorphism invariance**) If $\mathfrak{A} \cong \mathfrak{B}$, then $\mathfrak{A} \models_{\mathcal{L}} \varphi \iff \mathfrak{B} \models_{\mathcal{L}} \varphi$.
3. (**Finite occurrence**) Every $\varphi \in \mathcal{L}[\tau]$ belongs to $\mathcal{L}[\tau_0]$ for some finite subvocabulary $\tau_0 \subseteq \tau$.
4. (**Closure properties: Boole, Rel, Repl**) $\mathcal{L}$ contains atomic first-order sentences, is closed under Boolean connectives ($\neg, \land$), is closed under relativization to unary predicates ($\varphi^P$), and is closed under symbol renaming (replacement).

Assume that $\mathcal{L}$ extends first-order logic ($\mathrm{FO} \le \mathcal{L}$) and satisfies:

- (**Countable Compactness**) Every countable set of $\mathcal{L}$-sentences whose every finite subset has a model has a model (equivalently, the finite-dependence / Tarski–Vaught compactness property); and
- (**Downward Löwenheim–Skolem property**) Every satisfiable $\mathcal{L}$-sentence has a countable (finite or countably infinite) model.

Then $\mathcal{L}$ has the exact same expressive power as first-order logic ($\mathcal{L} \equiv \mathrm{FO}$): for every vocabulary $\tau$ and every $\varphi \in \mathcal{L}[\tau]$, there exists a first-order $\tau$-sentence $\psi \in \mathrm{FO}[\tau]$ such that $\mathfrak{A} \models_{\mathcal{L}} \varphi \iff \mathfrak{A} \models \psi$ for all $\tau$-structures $\mathfrak{A}$.

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Add a planned definition page for abstract regular logical systems $(\mathcal{L}, \models_{\mathcal{L}})$ following Ebbinghaus, Flum, and Thomas (1994, Chapter XIII, §1). Prove Lindström's theorem (Chapter XIII, §2): suppose toward a contradiction that some $\varphi \in \mathcal{L}[\tau]$ (with $\tau$ finite by finite occurrence) is not equivalent to any $\mathrm{FO}$-sentence. Using the finite number of $\equiv_m$-equivalence classes for each quantifier rank $m$, show that for every $m \in \mathbb{N}$ there exist $\tau$-structures $\mathfrak{A}_m \models_{\mathcal{L}} \varphi$ and $\mathfrak{B}_m \models_{\mathcal{L}} \neg \varphi$ with $\mathfrak{A}_m \equiv_m \mathfrak{B}_m$, hence a winning Duplicator strategy in the $m$-round Ehrenfeucht–Fraïssé game (`ehrenfeuchtfraisse-theorem.md`). Encode $(\mathfrak{A}_m, \mathfrak{B}_m)$ together with a discrete linear order and the back-and-forth partial-isomorphism sequence as a single expanded structure using relativization and Boolean closure in $\mathcal{L}$; apply countable compactness of $\mathcal{L}$ to obtain a nonstandard model containing an infinite back-and-forth system between $\mathfrak{A}^* \models_{\mathcal{L}} \varphi$ and $\mathfrak{B}^* \models_{\mathcal{L}} \neg \varphi$, apply Downward Löwenheim–Skolem of $\mathcal{L}$ to reduce both to countable structures, and conclude $\mathfrak{A}^* \cong \mathfrak{B}^*$ by Cantor's back-and-forth argument, contradicting isomorphism invariance of $\mathcal{L}$.

## Sources

- P. Lindström, "On extensions of elementary logic", *Theoria* 35(1) (1969), 1–11.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer, 1994, Chapter XIII, §§1–2 (Theorem 2.1).
