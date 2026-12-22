% Do the laws E73, E151 imply E125 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e73,axiom,![X,Y]: X = m(Y,m(Y,m(X,Y)))).
fof(e151,axiom,![X]: X = m(m(X,X),m(X,X))).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: X = m(Y,m(m(Y,X),Y))).
