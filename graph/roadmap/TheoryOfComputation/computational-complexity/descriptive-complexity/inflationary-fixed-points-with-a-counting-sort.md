# Inflationary fixed points with a counting sort

Use the following presentation of FP+C on finite relational structures $A$ of size $n$. In addition to the object sort $A$ there is a separate number sort $\{0,\ldots,n\}$ with its usual order. Start with sorted first-order logic with equality, quantification over either sort and typed relation variables. The input relations take objects only. Object terms are variables. Number terms are number variables or counts $\#x\,\varphi$, the number of objects satisfying $\varphi$ as the object variable $x$ varies. Counts can occur in number argument positions. No order on the objects is supplied by the number sort.

For a relation variable $R$ with a list of argument sorts, a matching list $\bar x$ of distinct variables and a formula $\varphi$, form $[\mathrm{ifp}_{R,\bar x}\,\varphi](\bar t)$ for terms of those sorts. Bind $R,\bar x$ in the body only. Holding all parameters fixed, start with $S_0=\varnothing$ and set

$$S_{i+1}=S_i\cup\{\bar a:A\models\varphi[R:=S_i,\bar x:=\bar a]\}.$$

Test $\bar t$ for membership in the stable relation. Each strict increase adds a tuple, so the stage exists even without a positivity restriction. Only closed formulas are sentences. The finite syntax and sort checks are decidable; isomorphisms act identically on numbers and transport each stage, so sentences define Boolean queries.

## Depends on

- [First-order logic on finite structures](finite-model-theory/first-order-logic-on-finite-structures.md)
- [Logics capturing PTIME on a class of structures](logics-capturing-ptime.md)

## Proof depends on

None.

## Expansion

Compare the number range, counting terms and mixed fixed-point arities with the formalism credited to Grädel and Otto in Grohe’s discussion.

## Sources

M. Grohe, *The Quest for a Logic Capturing PTIME*, LICS 2008, section on fixed-point logic with counting, for the setting. The syntax here is an explicit convention for the argument.
