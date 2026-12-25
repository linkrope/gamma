// eSLEAGGen.Fix Version 1.03 --  dk 20.11.97

const errVal = 0;
const predefined = $;
const arityConst = $;
const undef = -1;
const initialHeapSize = 8192;

alias HeapType = long;

HeapType[] Heap;
HeapType NextHeap;
long OutputSize;

const maxArity = $;
const refConst = $;
HeapType[maxArity] FreeList;

$ void EvalExpand()
{
    auto Heap1 = new HeapType[2 * Heap.length];

    for (size_t i = 0; i < Heap.length; ++i)
        Heap1[i] = Heap[i];
    Heap = Heap1;
}

void Reset()
{
    Heap = null;
}

$
void GetHeap(HeapType Arity, ref HeapType Node)
out (; DIV(Heap[Node], refConst) == 0)
{
    if (FreeList[Arity] == 0)
    {
        Node = NextHeap;
        if (NextHeap >= Heap.length - Arity - 1)
            EvalExpand;
        Heap[NextHeap] = 0;
        NextHeap += Arity + 1;
    }
    else
    {
        Node = FreeList[Arity];
        FreeList[Arity] = Heap[FreeList[Arity]];
        Heap[Node] = 0;
    }
}

void FreeHeap(HeapType Node)
in (Node >= 0)
{
    long RArity;
    HeapType i;

    if (DIV(Heap[Node], refConst) <= 0)
    {
        RArity = DIV(MOD(Heap[Node], refConst), arityConst);
        for (i = Node + 1; i <= Node + RArity; ++i)
            FreeHeap(Heap[i]);

        assert(DIV(Heap[Node], refConst) == 0);
        assert(Node > 0);

        Heap[Node] = FreeList[RArity];
        FreeList[RArity] = Node;
    }
    else
    {
        Heap[Node] -= refConst;
    }
}

long CountHeap()
{
    long HeapCells = NextHeap;
    HeapType Node;

    for (size_t i = 0; i < maxArity; ++i)
    {
        Node = FreeList[i];
        while (Node != 0)
        {
            HeapCells -= i + 1;
            Node = Heap[Node];
        }
    }
    return HeapCells;
}

$ long CountHeap()
{
    return NextHeap;
}

$ void SetErr(string message)
{
    error!"%s\n%s"(message, $Pos);
    ++ErrorCounter;
}

void Error(string message)
{
    SetPredErr(message);
}

void PredError(string message)
{
    import std.format : format;

    SetPredErr(format!"predicate %s failed"(message));
}

void SetPredErr(string message)
{
    error!"%s\n%s"(message, $Pos);
    ++ErrorCounter;
}

void AnalyseError(ref HeapType V, string message)
{
    import std.format : format;

    if (V == errVal)
        return;

    SetErr(format!"analysis in %s failed"(message));
    $
    Heap[errVal] += refConst;
    FreeHeap(V);
    $
    V = errVal;
}

bool Equal(HeapType Ptr1, HeapType Ptr2)
{
    if (Ptr1 == Ptr2)
    {
        return true;
    }
    else if (MOD(Heap[Ptr1], refConst) == MOD(Heap[Ptr2], refConst))
    {
        for (size_t i = 1; i <= DIV(MOD(Heap[Ptr1], refConst), arityConst); ++i)
        {
            if (!Equal(Heap[Ptr1 + i], Heap[Ptr2 + i]))
                return false;
        }
        return true;
    }
    return false;
}

void Eq(HeapType Ptr1, HeapType Ptr2, string ErrMsg)
{
    if (!Equal(Ptr1, Ptr2))
    {
        if (Ptr1 != errVal && Ptr2 != errVal)
            Error(ErrMsg);
    }
}

void UnEq(HeapType Ptr1, HeapType Ptr2, string ErrMsg)
{
    if (Equal(Ptr1, Ptr2))
    {
        if (Ptr1 != errVal && Ptr2 != errVal)
            Error(ErrMsg);
    }
}

bool EvalInitSucceeds()
{
    import std.string : lineSplitter;

    const magic = 1_818_326_597;
    enum name = "$";
    const tabTimeStamp = $;
    auto table = import(name).lineSplitter;
    long l;

    void readln(string fmt, Range, T)(ref Range range, ref T value)
    {
        import std.format : formattedRead;
        import std.range : front, popFront;

        range.front.formattedRead!fmt(value);
        range.popFront;
    }

    void LoadError(string msg)
    {
        error!"loading evaluator table %s failed: %s"(name, msg);
    }

    readln!"long %s"(table, l);
    if (l != magic)
    {
        LoadError("not an evaluator table");
        return false;
    }
    readln!"long %s"(table, l);
    if (l != tabTimeStamp)
    {
        LoadError("wrong time stamp");
        return false;
    }
    readln!"long %s"(table, l);
    if (l != predefined)
    {
        LoadError("wrong heap size");
        return false;
    }
    if (Heap is null)
        Heap = new HeapType[initialHeapSize];
    while (predefined >= Heap.length)
        EvalExpand;
    for (size_t i = 0; i <= predefined; ++i)
    {
        readln!"long %s"(table, l);
        Heap[i] = l;
    }
    readln!"long %s"(table, l);
    if (l != tabTimeStamp)
    {
        LoadError("file corrupt");
        return false;
    }
    for (size_t i = 0; i < maxArity; ++i)
        FreeList[i] = 0;
    NextHeap = predefined + 1;
    OutputSize = 0;
    return true;
}

// eSLEAGGen.Fix end
$
