# Polar Newton Schulz

One cubic Newton–Schulz update in exact arithmetic:
$X \mapsto \tfrac32 X - \tfrac12 X(X^{\mathsf T}X)$.
On a singular value $x$ the scalar update is $f(x)=(3x-x^3)/2$. For $0\lt x\lt \sqrt 3$ the first
step lands in $(0,1]$, where subsequent nonfixed iterates increase toward $1$. At $x=\sqrt 3$
the step gives zero, and for $x>\sqrt 3$ the signed scalar update is negative.
