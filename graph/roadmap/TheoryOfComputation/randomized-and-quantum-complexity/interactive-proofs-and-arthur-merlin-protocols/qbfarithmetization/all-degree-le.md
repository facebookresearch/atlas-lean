# Degree bound along an operator list

`AllDegreeLE D ops f` holds when every operator of
`ops` acts on a function of degree at most $D$ in that operator's variable: for `o :: os`, the
function `applyOps os f` has degree at most $D$ in `o.var`, and the condition holds for `os`.
