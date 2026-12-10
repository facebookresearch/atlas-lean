# Eval From

Follow at most `fuel` query edges from an entry or exit: return the label at an exit; at a
query, return false if fuel is zero, and otherwise read the selected input bit and follow its
successor with one less unit of fuel.
