% Do the laws E65, E228 imply E270 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e65,axiom,![X,Y]: X = m(Y,m(X,m(Y,X)))).
fof(e228,axiom,![X,Y]: X = m(m(Y,m(Y,X)),X)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: X = m(m(m(Y,X),X),X)).
