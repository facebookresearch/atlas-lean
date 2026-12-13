# Consecutive Pairs length

A list of `m` points has `m - 1` consecutive pairs (natural subtraction, so none for the empty
list): `(points.zip (points.drop 1)).length = points.length - 1`.
