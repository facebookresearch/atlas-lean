# Stage of an operator list

`stage ops f i` is the function $O_{i+1}(\cdots(O_k f))$ left
after removing the first $i$ operators of `ops = [O₁, …, Oₖ]`: `applyOps (ops.drop i) f`. Stage
$0$ is the whole evaluation and stage $k$ is $f$; operator `ops[i]` acts on stage $i + 1$.
