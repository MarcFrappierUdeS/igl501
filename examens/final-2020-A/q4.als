open util/ordering [State] as st

enum Event {init, creer, term, aff, lib}

sig Processus {}

sig Processeur {}

sig State {
...
}

pred Creer[p:Processus, s,s':State]
{
// précondition

// postcondition
s'.event = creer 

// no change

}

pred Term[p:Processus, s,s':State]
{
// précondition

// postcondition
s'.event = term 

// no change

}

pred Aff[p:Processus, r:Processeur, s,s':State]
{
// précondition


// postcondition

s'.event = aff

// no change

}

pred Lib[p:Processus, r:Processeur, s,s':State]
{
// précondition


// postcondition

s'.event = lib

// no change

}

pred Init[s:State]
{

s.event = init
}

pred Transition[s,s':State]
{
some p:Processus, r:Processeur |
		 Creer[p,s,s']
	or Term[p,s,s']
  or Aff[p,r,s,s']
  or Lib[p,r,s,s']
}

pred TraceValide[]
{
		Init[st/first]
and	all s : State-st/last |	let s' = st/next[s]	| Transition[s,s']
}

run/check PeutTerminer
{

} for 11 State, exactly 2 Processus, exactly 2 Processeur

pred Inv[s:State]
{

}

run/check UnSeul 
{

}
for 2 State, 3 Processus, 3 Processeur

run/check AffTerm
{

} for 11 State, exactly 2 Processus, exactly 2 Processeur
