# Card Ge

The formula $\exists^{\ge k} x\, \theta(x, \bar y)$: there are at least $k$ distinct elements
$x$ with $\theta(x, \bar y)$. It says that there are $x_0, \dots, x_{k-1}$ with
$\bigwedge_{i \neq j} x_i \neq x_j$ and $\bigwedge_i \theta(x_i, \bar y)$; it is the version of
Mathlib's `FirstOrder.Language.Sentence.cardGe` relativized to `θ`.
