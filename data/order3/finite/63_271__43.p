% Do the laws E63, E271 imply E43 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e63,axiom,![X,Y]: X = m(Y,m(X,m(X,Y)))).
fof(e271,axiom,![X,Y]: X = m(m(m(Y,X),X),Y)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: m(X,Y) = m(Y,X)).
