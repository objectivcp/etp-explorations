% Do the laws E49, E65 imply E39 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e49,axiom,![X,Y]: X = m(X,m(X,m(Y,X)))).
fof(e65,axiom,![X,Y]: X = m(Y,m(X,m(Y,X)))).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: m(X,X) = m(Y,X)).
