# Henkin completeness of Church's simple type theory

Fix the classical natural deduction calculus $\mathfrak{NK}_{\beta\mathfrak{fb}}$ and the typed signature $\Sigma$ described below. For every sufficiently $\Sigma$-pure set $\Phi$ of sentences and every sentence $A$, if every $\Sigma$-Henkin model satisfying all of $\Phi$ also satisfies $A$, then $\Phi\Vdash A$ has a derivation in this calculus. The conditional here is a metatheorem. It is not an object-language implication and its premise is consequence from a whole theory, not validity in the absence of premises.

**Language.** Types are generated freely from the base types $o$ of truth values and $\iota$ of individuals by forming $\alpha \to \beta$. For each type $\alpha$ there are countably infinitely many variables of type $\alpha$. A signature $\Sigma$ is a set of typed constants that contains the logical constants $\neg_{o \to o}$, $\vee_{o \to o \to o}$ and $\Pi^\alpha_{(\alpha \to o) \to o}$ for every type $\alpha$ and no primitive equality; its other constants are *parameters*. Each set $\Sigma_\alpha$ of constants of type $\alpha$ is infinite, and all of them have one common cardinality $\aleph_s$. The formulas $\mathrm{wff}_\alpha(\Sigma)$ of type $\alpha$ are built from variables and constants by application and $\lambda$-abstraction, with alphabetic variants identified, and $A \equiv_\beta B$ is $\beta$-convertibility. A *sentence* is a closed formula of type $o$. As abbreviations, $\forall X_\alpha\, A$ is $\Pi^\alpha(\lambda X_\alpha\, A)$, $A \Rightarrow B$ is $(\neg A) \vee B$, $F_o$ is $\neg \forall P_o\, (P \vee \neg P)$, and Leibniz equality $A \doteq_\alpha B$ is $\forall P_{\alpha \to o}\, (P A \Rightarrow P B)$ with $P$ not free in $A$ or $B$.

**Calculus.** $\mathfrak{NK}_{\beta\mathfrak{fb}}$ derives judgments $\Phi \Vdash A$, where $\Phi$ is a set of sentences and $A$ a sentence; $\Phi * A$ is $\Phi \cup \{A\}$. Its rules are:

- $\Phi \Vdash A$ for every $A \in \Phi$;
- from $\Phi \Vdash A$ and $A \equiv_\beta B$ infer $\Phi \Vdash B$;
- from $\Phi * A \Vdash F_o$ infer $\Phi \Vdash \neg A$, and from $\Phi * \neg A \Vdash F_o$ infer $\Phi \Vdash A$;
- from $\Phi \Vdash \neg A$ and $\Phi \Vdash A$ infer $\Phi \Vdash C$;
- from $\Phi \Vdash A$, or from $\Phi \Vdash B$, infer $\Phi \Vdash A \vee B$;
- from $\Phi \Vdash A \vee B$, $\Phi * A \Vdash C$ and $\Phi * B \Vdash C$ infer $\Phi \Vdash C$;
- from $\Phi \Vdash G\, w$, for a parameter $w$ of type $\alpha$ that occurs neither in $\Phi$ nor in $G$, infer $\Phi \Vdash \Pi^\alpha G$;
- from $\Phi \Vdash \Pi^\alpha G$ infer $\Phi \Vdash G\, A$, for every closed formula $A$ of type $\alpha$;
- (functional extensionality) from $\Phi \Vdash \forall X_\alpha\, (G X \doteq_\beta H X)$ infer $\Phi \Vdash G \doteq_{\alpha \to \beta} H$;
- (Boolean extensionality) from $\Phi * A \Vdash B$ and $\Phi * B \Vdash A$ infer $\Phi \Vdash A \doteq_o B$.

**Henkin models.** A *$\Sigma$-Henkin model* consists of nonempty domains $D_\alpha$, one for each type, with $D_o = \{\mathsf T, \mathsf F\}$ and each $D_{\alpha \to \beta}$ a set of functions from $D_\alpha$ to $D_\beta$, together with an evaluation that gives every formula, under every assignment of values to the variables, a value of its type. The evaluation returns the assigned value on variables, takes applications to function application, depends only on the values of the free variables, and is invariant under $\beta$-conversion. Under it, $\neg$, $\vee$ and every $\Pi^\alpha$ denote negation, disjunction and the test for being the constant function with value $\mathsf T$ on $D_\alpha$. Finally, for every type $\alpha$ the domain $D_{\alpha \to \alpha \to o}$ contains the identity relation on $D_\alpha$. A model satisfies a sentence $A$ if $A$ evaluates to $\mathsf T$, and satisfies $\Phi$ if it satisfies every sentence in $\Phi$. A set $\Phi$ of sentences is *sufficiently $\Sigma$-pure* if, for every type $\alpha$, there is a set of parameters of type $\alpha$ of the same cardinality as $\mathrm{wff}_\alpha(\Sigma)$, none of which occurs in a sentence of $\Phi$.

## Remarks

The source proves soundness and completeness of $\mathfrak{NK}_{\beta\mathfrak{fb}}$ for its class $\mathfrak M_{\beta\mathfrak{fb}}$ of models with properties $\mathfrak q$, $\mathfrak f$ and $\mathfrak b$, whose function domains need not consist of functions; its $\Sigma$-Henkin models are the models of that class over a frame. Every model in $\mathfrak M_{\beta\mathfrak{fb}}$ is isomorphic to a model over a frame, and isomorphisms preserve both sentence truth and properties $\mathfrak q$, $\mathfrak f$ and $\mathfrak b$, which transfers the completeness conclusion to the displayed model class. The calculus has no description or choice operators and no primitive equality.

Soundness is the reverse direction, proved in Theorem 7.3 without the sufficient-purity hypothesis. It is not an extra conclusion required of this completeness target.

## Depends on

- The typed syntax, signatures, sentences and $\beta$-conversion in §§2.1–2.2 and the signature-size convention in Remark 3.16. The language has no primitive equality.
- The derivability judgment of Definition 7.1 and Figures 6–7, sufficient $\Sigma$-purity (Definition 6.3), and satisfaction in $\Sigma$-Henkin models (Definitions 3.41, 3.49–3.50).

## Proof depends on

- The saturated abstract consistency property of calculus-consistent theories (Lemma 7.5) and model existence for sufficiently pure consistent theories (Theorem 7.6, using Theorem 6.34).
- The transfer from models in $\mathfrak M_{\beta\mathfrak{fb}}$ to isomorphic models over frames (Theorem 3.68 and Lemma 3.67), equivalently the Henkin-model existence formulation in Theorem 6.35.
- Adding $\neg A$ preserves sufficient purity because the sentence mentions only finitely many constants. If no Henkin model satisfies $\Phi\cup\{\neg A\}$, the set is inconsistent, and the classical contradiction rule yields $\Phi\Vdash A$ (proof of Corollary 7.7).

## Expansion

The higher-order language, the calculus, and its evaluation in Henkin models are statement prerequisites. The model-existence and isomorphism results are proof prerequisites. The general semantics of an untyped second-order relational language is not a substitute for these interfaces. This page does not assert completeness for full standard models or for a calculus with descriptions or a choice operator.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Sections 2.1 and 2.2 (pp. 1029–1030, the language and Leibniz equality), Remark 3.16 and Definition 3.18 (p. 1038, assumptions on $\Sigma$ and evaluations), Definitions 3.4, 3.41 and 3.46 (pp. 1035 and 1044–1046, frames, $\Sigma$-models and the properties $\mathfrak q$, $\mathfrak f$ and $\mathfrak b$), Definitions 3.49 and 3.50 and Remark 3.52 (p. 1048, model classes, $\Sigma$-Henkin models and Andrews' observation), Lemma 3.67 and Theorem 3.68 (pp. 1053–1054, isomorphism and preservation), Lemma 4.2 and Theorem 4.3 (pp. 1055–1056, Leibniz equality and extensionality), Definition 6.3 (p. 1064, sufficiently $\Sigma$-pure), Theorems 6.34 and 6.35 (pp. 1078–1079, model existence), Definition 7.1 with Figures 6 and 7 (pp. 1080–1081, the calculus), Theorem 7.3 and the paragraph before it (p. 1081, soundness, and completeness for Henkin models), and Lemma 7.5, Theorem 7.6 and Corollary 7.7 (pp. 1083–1084, completeness).
