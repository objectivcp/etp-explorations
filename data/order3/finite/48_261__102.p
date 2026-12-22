% Do the laws E48, E261 imply E102 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e48,axiom,![X,Y]: X = m(X,m(X,m(X,Y)))).
fof(e261,axiom,![X,Y]: X = m(m(m(X,Y),X),Y)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: X = m(X,m(m(X,Y),Y))).
